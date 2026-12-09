import FivePointMonotone.TaskStatements.PhaseDiagram.Domain

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone.PhaseDiagram.Domain
open FivePointMonotone.Foundation
open MeasureTheory Filter Set

noncomputable section

private lemma endpoint_mem : triangle endpoint := by
  norm_num [triangle, endpoint, DepthDomain]

namespace Sector

open Lean.Grind.CommRing

private def nonneg : Poly → Bool
  | .num k => decide (0 ≤ k)
  | .add k _ p => decide (0 ≤ k) && nonneg p

private def coord (a b : ℕ) : Expr :=
  .add (.mul (.natCast a) (.var 0)) (.mul (.natCast b) (.var 1))

/-- Multiplying each moment base by d² clears the denominators for depths a/d and b/d. -/
private def lifted (n : ℕ) (a b d : Expr) : Expr :=
  let two := Expr.natCast 2
  let u := Expr.mul d (.sub d a)
  let v := Expr.mul d (.sub d b)
  let w := Expr.add (.pow d 2) (.mul a b)
  let r := Expr.mul two (.pow a 2)
  let s := Expr.mul two (.pow b 2)
  .add (.mul two (.add (.pow u n) (.pow v n)))
    (.add (.mul (.natCast 4) (.pow w n)) (.add (.pow r n) (.pow s n)))

/-- Substitute x = au + bv, y = cu + dv and homogenize using D = x + y + w.
The parameters and the endpoint are (x, x+w)/(2D) and (0, D)/(2D). -/
private def chart (a b c d n : ℕ) : Expr :=
  let x := coord a b
  let y := coord c d
  let w := Expr.var 2
  let D := Expr.add (.add x y) w
  let denom := Expr.mul (.natCast 2) D
  .sub (lifted n x (.add x w) denom) (lifted n (.natCast 0) D denom)

/-- Normalize the integer polynomial with Lean's commutative ring solver. -/
private def check (a b c d n : ℕ) : Bool := nonneg (chart a b c d n).toPoly_k

private def ctx (u v w : ℝ) : Context ℝ :=
  .branch 1 (.leaf u) (.branch 2 (.leaf v) (.leaf w))

variable {u v w : ℝ}

private lemma mon_nonneg (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (m : Mon) :
    0 ≤ m.denote (ctx u v w) := by
  have h (i : Var) : 0 ≤ i.denote (ctx u v w) := by
    rw [Var.denote, ctx, Lean.RArray.get_eq_getImpl]
    simp only [Lean.RArray.getImpl]
    split_ifs <;> assumption
  induction m with
  | unit => exact zero_le_one
  | mult p m ih =>
    rw [Mon.denote, Power.denote_eq]
    exact mul_nonneg (pow_nonneg (h _) _) ih

private lemma poly_nonneg (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) {p : Poly}
    (h : nonneg p = true) : 0 ≤ p.denote (ctx u v w) := by
  induction p with
  | num k =>
    simp [nonneg] at h
    exact Int.cast_nonneg h
  | add k m p ih =>
    simp only [nonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Poly.denote, zsmul_eq_mul]
    exact add_nonneg (mul_nonneg (Int.cast_nonneg h.1) (mon_nonneg hu hv hw m)) (ih h.2)

private lemma lifted_eval (n : ℕ) (p : Param) (e : Context ℝ) (a b d : Expr)
    (ha : a.denote e = 2 * p.1) (hb : b.denote e = 2 * p.2) (hd : d.denote e = 2) :
    (lifted n a b d).denote e = 4^n * momentAt n p := by
  change 2 * ((d.denote e * (d.denote e - a.denote e))^n +
    (d.denote e * (d.denote e - b.denote e))^n) +
    (4 * (d.denote e ^ 2 + a.denote e * b.denote e)^n +
      ((2 * a.denote e ^ 2)^n + (2 * b.denote e ^ 2)^n)) = _
  rw [ha, hb, hd]
  unfold momentAt familyEnergy depthEnergy
  rw [show 2 * (2 - 2 * p.1) = 4 * (1 + -p.1) by ring,
      show 2 * (2 - 2 * p.2) = 4 * (1 + -p.2) by ring,
      show 2^2 + 2 * p.1 * (2 * p.2) = 4 * (1 + p.1 * p.2) by ring,
      show 2 * (2 * p.1)^2 = 4 * (1 + (2 * p.1^2 - 1)) by ring,
      show 2 * (2 * p.2)^2 = 4 * (1 + (2 * p.2^2 - 1)) by ring]
  simp only [mul_pow]
  ring

private lemma at_chart {a b c d n : ℕ} {p : Param} (ok : check a b c d n = true)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hx : a * u + b * v = 2 * p.1) (hy : c * u + d * v = 1 - 2 * p.2)
    (hz : w = 2 * (p.2 - p.1)) : 0 ≤ shiftedMoment n p := by
  unfold check at ok
  rw [Expr.toPoly_k_eq_toPoly] at ok
  have h := poly_nonneg hu hv hw ok
  rw [Expr.denote_toPoly] at h
  let e := ctx u v w
  let x := coord a b
  let y := coord c d
  let t := Expr.var 2
  let D := Expr.add (.add x y) t
  let denom := Expr.mul (.natCast 2) D
  have hx' : x.denote e = 2 * p.1 := hx
  have hy' : y.denote e = 1 - 2 * p.2 := hy
  have ht : t.denote e = 2 * (p.2 - p.1) := hz
  have hd : D.denote e = 1 := by
    change x.denote e + y.denote e + t.denote e = 1
    rw [hx', hy', ht]
    ring
  have hd' : denom.denote e = 2 := by
    change 2 * D.denote e = 2
    rw [hd, mul_one]
  have hb : (Expr.add x t).denote e = 2 * p.2 := by
    change x.denote e + t.denote e = _
    rw [hx', ht]
    ring
  have he : D.denote e = 2 * endpoint.2 := by rw [hd]; norm_num [endpoint]
  have h0 : (Expr.natCast 0).denote e = 2 * endpoint.1 := by
    change (0 : ℝ) = 2 * 0
    norm_num
  change 0 ≤ (lifted n x (.add x t) denom).denote e -
    (lifted n (.natCast 0) D denom).denote e at h
  rw [lifted_eval n p e _ _ _ hx' hb hd', lifted_eval n endpoint e _ _ _ h0 he hd',
    ← mul_sub] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

private def allCharts (n : ℕ) : Bool :=
  check 1 3 0 2 n && check 3 1 2 2 n && check 1 1 2 3 n && check 1 0 3 1 n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem all_checked {n : ℕ} (hn : 2 ≤ n) (h6 : n ≤ 6) : allCharts n = true := by
  interval_cases n <;> decide +kernel

/-- Coordinates x = 2a, y = 1 - 2b, w = 2(b - a) fill the standard simplex.
The rays (1,0), (3,2), (1,2), (1,3), (0,1) divide the (x,y)-quadrant
into four sectors on which the homogenized difference has nonnegative coefficients. -/
private lemma cover {n : ℕ} {p : Param} (hp : triangle p) (ok : allCharts n = true) :
    0 ≤ shiftedMoment n p := by
  simp only [allCharts, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := ok
  obtain ⟨ha, hab, hb⟩ := hp
  let x := 2 * p.1
  let y := 1 - 2 * p.2
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y; linarith
  have hw : 0 ≤ 2 * (p.2 - p.1) := by linarith
  rcases le_total (3*y) (2*x) with h | h
  · refine at_chart (u := x - 3*y/2) (v := y/2) h₁ (by linarith) (by linarith) hw ?_ ?_ rfl
    all_goals norm_num [x, y]; ring
  rcases le_total y (2*x) with h' | h'
  · refine at_chart (u := x/2 - y/4) (v := 3*y/4 - x/2) h₂ (by linarith) (by linarith) hw ?_ ?_ rfl
    all_goals norm_num [x, y]; ring
  rcases le_total y (3*x) with h'' | h''
  · refine at_chart (u := 3*x - y) (v := y - 2*x) h₃ (by linarith) (by linarith) hw ?_ ?_ rfl
    all_goals norm_num [x, y]; ring
  · refine at_chart (u := x) (v := y - 3*x) h₄ hx (by linarith) hw ?_ ?_ rfl
    all_goals norm_num [x, y]

end Sector

private lemma low_degree : LowDegreeMoments := by
  intro p hp n hn h6
  by_cases h1 : n = 1
  · subst n
    have h : shiftedMoment 1 p = 2 * (p.1 + p.2 - 1/2)^2 := by
      unfold shiftedMoment momentAt familyEnergy depthEnergy endpoint
      dsimp
      ring
    rw [h]
    positivity
  exact Sector.cover hp (Sector.all_checked (by omega) h6)

/-- The same factor exp(-l) occurs in every shifted Taylor coefficient. -/
private def weight (n : ℕ) (l : ℝ) := l ^ n * gaussian l (-1)

private def raw (ν : Measure ℝ) (n : ℕ) := ∫ l, weight n l ∂ν

private def scaled (ν : Measure ℝ) (n : ℕ) := raw ν n / n.factorial

variable {V : ℝ → ℝ} {ν : Measure ℝ}

private lemma ae_nonneg (hν : gaussianSpectrum V ν) : ∀ᵐ l ∂ν, 0 ≤ l := by
  simpa [ae_iff, not_le, Iio] using hν.1

private lemma weight_integrable (hν : gaussianSpectrum V ν) (n : ℕ) :
    Integrable (weight n) ν :=
  hν.2.2.1 (-1) (by norm_num) n

private lemma raw_pos (hν : gaussianSpectrum V ν) (n : ℕ) : 0 < raw ν n := by
  have hn : 0 ≤ᵐ[ν] weight n := by
    filter_upwards [ae_nonneg hν] with l hl
    exact mul_nonneg (pow_nonneg hl _) (Real.exp_pos _).le
  apply (integral_pos_iff_support_of_nonneg_ae hn (weight_integrable hν n)).mpr
  refine lt_of_lt_of_le (pos_iff_ne_zero.mpr hν.2.1) (measure_mono ?_)
  intro l hl
  exact (mul_pos (pow_pos (mem_Ioi.mp hl) n) (Real.exp_pos _)).ne'

private lemma scaled_pos (hν : gaussianSpectrum V ν) (n : ℕ) : 0 < scaled ν n :=
  div_pos (raw_pos hν n) (by positivity)

private lemma pointwise_series (l t : ℝ) :
    HasSum (fun n : ℕ => weight n l / n.factorial * (1 + t)^n) (gaussian l t) := by
  have he : gaussian l t = Real.exp (l * (1 + t)) * gaussian l (-1) := by
    unfold gaussian
    rw [← Real.exp_add, show l * (1 + t) + l * (-1) = l * t by ring]
  rw [he, Real.exp_eq_exp_ℝ]
  refine ((NormedSpace.expSeries_div_hasSum_exp (l * (1 + t))).mul_right
    (gaussian l (-1))).congr_fun ?_
  intro n
  rw [weight, mul_pow]
  ring

/-- For l ≥ 0 and -1 ≤ t < 1 the shifted exponential series has nonnegative
terms, so we can integrate its partial sums by monotone convergence. -/
private lemma spectrum_series (hν : gaussianSpectrum V ν) :
    TaylorRepresentation (pullbackPotential V) (scaled ν) := by
  intro t ht
  let F := fun (n : ℕ) (l : ℝ) => weight n l / n.factorial * (1 + t)^n
  let S := fun (N : ℕ) (l : ℝ) => ∑ n ∈ Finset.range N, F n l
  have ht' : 0 ≤ 1 + t := by linarith [ht.1]
  have hF (n : ℕ) : Integrable (F n) ν :=
    ((weight_integrable hν n).div_const n.factorial).mul_const _
  have hS (N : ℕ) : Integrable (S N) ν :=
    integrable_finsetSum _ fun n _ => hF n
  have hi : Integrable (fun l => gaussian l t) ν := by
    simpa using hν.2.2.1 t ht.2 0
  have hm : ∀ᵐ l ∂ν, Monotone fun N => S N l := by
    filter_upwards [ae_nonneg hν] with l hl
    apply monotone_nat_of_le_succ
    intro N
    unfold S
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (by unfold F weight gaussian; positivity)
  have h := integral_tendsto_of_tendsto_of_monotone hS hi hm
    (Eventually.of_forall fun l => (pointwise_series l t).tendsto_sum_nat)
  have he (N : ℕ) : (∫ l, S N l ∂ν) = ∑ n ∈ Finset.range N, scaled ν n * (1+t)^n := by
    unfold S
    rw [integral_finsetSum _ fun n _ => hF n]
    simp only [F, integral_mul_const, integral_div, scaled, raw]
  simp_rw [he, ← hν.2.2.2 t ht.2] at h
  exact (hasSum_iff_tendsto_nat_of_nonneg
    (fun n => mul_nonneg (scaled_pos hν n).le (pow_nonneg ht' n)) _).mpr h

private lemma family_series (hν : gaussianSpectrum V ν) {p : Param} (hp : triangle p) :
    HasSum (fun n => scaled ν n * momentAt n p) (familyEnergy (pullbackPotential V) p) := by
  obtain ⟨ha, hab, hb⟩ := hp
  have h (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
      -x ∈ Ico (-1 : ℝ) 1 ∧ 2*x^2 - 1 ∈ Ico (-1 : ℝ) 1 := by
    rw [mem_Ico, mem_Ico]
    constructor
    · constructor <;> linarith
    · constructor <;> nlinarith
  obtain ⟨ha₁, ha₂⟩ := h p.1 ha (hab.trans hb)
  obtain ⟨hb₁, hb₂⟩ := h p.2 (ha.trans hab) hb
  have hz : p.1 * p.2 ∈ Ico (-1 : ℝ) 1 := by
    constructor <;> nlinarith [ha.trans hab, hab.trans hb]
  have hs := spectrum_series hν
  have h₁ := ((hs _ ha₁).mul_left 2).add ((hs _ hb₁).mul_left 2)
  have h₂ := h₁.add ((hs _ hz).mul_left 4)
  refine ((h₂.add (hs _ ha₂)).add (hs _ hb₂)).congr_fun ?_
  intro n
  unfold momentAt familyEnergy depthEnergy
  ring

/-- Integrate the square (m₆ l - m₇)² against the sixth weighted moment. -/
private lemma log_convex (hν : gaussianSpectrum V ν) :
    raw ν 7 ^ 2 ≤ raw ν 6 * raw ν 8 := by
  let a := raw ν 6
  let b := raw ν 7
  have h : 0 ≤ ∫ l, (a^2 * weight 8 l - 2*a*b * weight 7 l + b^2 * weight 6 l) ∂ν := by
    apply integral_nonneg
    intro l
    change 0 ≤ a^2 * weight 8 l - 2*a*b * weight 7 l + b^2 * weight 6 l
    rw [show a^2 * weight 8 l - 2*a*b * weight 7 l + b^2 * weight 6 l =
      weight 6 l * (a*l - b)^2 by unfold weight; ring]
    unfold weight gaussian
    positivity
  have hi := weight_integrable hν
  rw [integral_add (((hi 8).const_mul _).sub' ((hi 7).const_mul _)) ((hi 6).const_mul _),
      integral_sub ((hi 8).const_mul _) ((hi 7).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at h
  change 0 ≤ a^2 * raw ν 8 - 2*a*b * raw ν 7 + b^2 * raw ν 6 at h
  apply le_of_mul_le_mul_left _ (raw_pos hν 6)
  unfold a b at h
  linarith only [h]

/-- A cubic majorization on the positive half-line gives a linear bound on moments. -/
private lemma linear_bound (hν : gaussianSpectrum V ν) (d : ℕ) (A B C : ℝ)
    (h : ∀ l : ℝ, 0 ≤ l → A * l^d ≤ B + C * l^3) :
    A * raw ν (6 + d) ≤ B * raw ν 6 + C * raw ν 9 := by
  have hi := weight_integrable hν
  unfold raw
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi 6).const_mul B) ((hi 9).const_mul C)]
  refine integral_mono_ae ((hi _).const_mul A)
    (((hi 6).const_mul B).add ((hi 9).const_mul C)) ?_
  filter_upwards [ae_nonneg hν] with l hl
  have hw : 0 ≤ weight 6 l := mul_nonneg (pow_nonneg hl _) (Real.exp_pos _).le
  convert mul_le_mul_of_nonneg_right (h l hl) hw using 1
  · unfold weight
    rw [pow_add]
    ring
  · unfold weight
    ring

/-- The two cubic bounds use square certificates at the same rational point, 159/20. -/
private lemma cubic_seven (l : ℝ) (hl : 0 ≤ l) : 3600 * l^1 ≤ 19152 + 19 * l^3 := by
  have hs : 0 ≤ (l - 159/20)^2 * (l + 159/10) := by positivity
  nlinarith only [hs, hl]

private lemma cubic_eight (l : ℝ) (hl : 0 ≤ l) : 450 * l^2 ≤ 9576 + 38 * l^3 := by
  have hs : 0 ≤ (l - 159/20)^2 * (l + 159/40) := by positivity
  nlinarith only [hs, sq_nonneg l]

private lemma mixing : MomentMixing := by
  intro V ν hν
  refine ⟨scaled ν, scaled_pos hν, ?_, ?_, ?_, ?_⟩
  · intro p hp
    refine ((family_series hν hp).sub (family_series hν endpoint_mem)).congr_fun ?_
    intro n
    rw [shiftedMoment, mul_sub]
  · norm_num [scaled, Nat.factorial]
    linarith only [log_convex hν]
  · have h := linear_bound hν 1 _ _ _ cubic_seven
    norm_num [scaled, Nat.factorial] at h ⊢
    linarith only [h]
  · have h := linear_bound hν 2 _ _ _ cubic_eight
    norm_num [scaled, Nat.factorial] at h ⊢
    linarith only [h]

/-- R03. Low-degree moment bounds and the shifted expansion of a Gaussian mixture. -/
theorem a05 : a05Spec :=
  ⟨low_degree, mixing⟩

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain
