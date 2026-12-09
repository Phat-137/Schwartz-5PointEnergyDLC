import FivePointMonotone.TaskStatements.PhaseDiagram.Domain

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone.PhaseDiagram.Domain
open Filter MeasureTheory Set

noncomputable section

namespace A08

variable {a b s l t v : ℝ} {V : ℝ → ℝ} {ν : Measure ℝ}

/-! R07 and R09. Transport the two one-dimensional certificates to the
upper regions, using only the discrete convexity of natural powers. -/

private lemma moment_eq (n : ℕ) (a b : ℝ) :
    momentAt n (a,b) = 2 * (1-a)^n + 2 * (1-b)^n + 4 * (1+a*b)^n +
      (2*a^2)^n + (2*b^2)^n := by
  unfold momentAt familyEnergy Foundation.depthEnergy
  simp only [← sub_eq_add_neg, show 1 + (2*a^2-1) = 2*a^2 by ring,
    show 1 + (2*b^2-1) = 2*b^2 by ring]

private lemma power_tangent {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ) :
    (n + 1 : ℝ) * u^n * (v-u) ≤ v^(n+1) - u^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr := mul_nonneg (mul_nonneg (show 0 ≤ (n + 1 : ℝ) by positivity)
      (pow_nonneg hu n)) (sq_nonneg (v-u))
    rw [Nat.cast_succ, pow_succ v (n+1), pow_succ u (n+1), pow_succ u n]
    linear_combination mul_le_mul_of_nonneg_left ih hv + hr

private lemma powers_compare {x y u : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (h5 : x^5 ≤ u * y^5) {n : ℕ} (hn : 5 ≤ n) : x^n ≤ u * y^n := by
  induction n, hn using Nat.le_induction with
  | base => exact h5
  | succ n _ ih =>
    rw [pow_succ, pow_succ, ← mul_assoc]
    exact mul_le_mul ih hxy hx ((pow_nonneg hx n).trans ih)

/-- The first coordinate may stay fixed, as it does on the product boundary. -/
private lemma moment_mono {x y : ℝ} (hp : DepthDomain a b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x ≤ a) (hyb : y ≤ b)
    (hx5 : x = a ∨ (1-x)^5 < 2*y*(1+x*y)^5)
    (hy5 : (1-y)^5 < 2*x*(1+x*y)^5) {n : ℕ} (hn : 6 ≤ n) :
    shiftedMoment n (x,y) ≤ shiftedMoment n (a,b) := by
  obtain ⟨ha, hab, hb⟩ := hp
  obtain _ | n := n
  · omega
  have hn' : 5 ≤ n := by omega
  have h₁ := power_tangent (show 0 ≤ 1-x by linarith) (show 0 ≤ 1-a by linarith) n
  have h₂ := power_tangent (show 0 ≤ 1-y by linarith) (show 0 ≤ 1-b by linarith) n
  have hxy : 0 ≤ x*y := mul_nonneg hx hy
  have h₃ := power_tangent (show 0 ≤ 1+x*y by positivity)
    (show 0 ≤ 1+a*b from by have := ha.trans hab; positivity) n
  have h₄ := pow_le_pow_left₀ (show 0 ≤ 2*x^2 by positivity)
    (show 2*x^2 ≤ 2*a^2 by nlinarith) (n+1)
  have h₅ := pow_le_pow_left₀ (show 0 ≤ 2*y^2 by positivity)
    (show 2*y^2 ≤ 2*b^2 by nlinarith) (n+1)
  have h₆ : (1-x)^n*(a-x) ≤ 2*y*(1+x*y)^n*(a-x) := by
    rcases hx5 with he | h5
    · simp [he]
    exact mul_le_mul_of_nonneg_right
      (powers_compare (by linarith) (by linarith) h5.le hn') (sub_nonneg.mpr hxa)
  have h₇ := mul_le_mul_of_nonneg_right
    (powers_compare (by linarith) (by linarith) hy5.le hn') (sub_nonneg.mpr hyb)
  have h₈ := mul_nonneg (pow_nonneg (show 0 ≤ 1+x*y by positivity) n)
    (mul_nonneg (sub_nonneg.mpr hxa) (sub_nonneg.mpr hyb))
  have hc : 0 ≤ (n+1 : ℝ) := by positivity
  unfold shiftedMoment
  rw [moment_eq _ x y, moment_eq _ a b]
  linear_combination 2 * h₁ + 2 * h₂ + 4 * h₃ + h₄ + h₅ +
    2 * mul_le_mul_of_nonneg_left h₆ hc + 2 * mul_le_mul_of_nonneg_left h₇ hc +
    4 * mul_nonneg hc h₈

private lemma power_convex {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    2*x^(n+1) ≤ x^n + x^(n+2) := by
  rw [pow_succ x (n+1), pow_succ x n]
  linear_combination mul_nonneg (pow_nonneg hx n) (sq_nonneg (x-1))

private lemma moment_convex (hp : DepthDomain a b) (n : ℕ) :
    2*momentAt (n+1) (a,b) ≤ momentAt n (a,b) + momentAt (n+2) (a,b) := by
  obtain ⟨ha, hab, hb⟩ := hp
  have := ha.trans hab
  simp only [moment_eq]
  linear_combination
    2 * power_convex (show 0 ≤ 1-a by linarith) n +
    2 * power_convex (show 0 ≤ 1-b by linarith) n +
    4 * power_convex (show 0 ≤ 1+a*b by positivity) n +
    power_convex (show 0 ≤ 2*a^2 by positivity) n +
    power_convex (show 0 ≤ 2*b^2 by positivity) n

private lemma moment_tail (hp : DepthDomain a b) {m n : ℕ} (hmn : m ≤ n)
    (hm : 0 < shiftedMoment m (a,b)) (hstep : momentAt m (a,b) < momentAt (m+1) (a,b)) :
    0 ≤ shiftedMoment n (a,b) := by
  have h : momentAt m (a,b) ≤ momentAt n (a,b) ∧ momentAt n (a,b) < momentAt (n+1) (a,b) := by
    induction n, hmn using Nat.le_induction with
    | base => exact ⟨le_rfl, hstep⟩
    | succ n _ ih =>
      exact ⟨ih.1.trans ih.2.le, by linarith only [ih.2, moment_convex hp n]⟩
  have he : momentAt n endpoint ≤ momentAt m endpoint := by
    simp only [endpoint, moment_eq]
    have hu : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x^n ≤ x^m :=
      fun _ h₀ h₁ => pow_le_pow_of_le_one h₀ h₁ hmn
    gcongr 2 * ?_ + 2 * ?_ + 4 * ?_ + ?_ + ?_ <;> exact hu _ (by norm_num) (by norm_num)
  unfold shiftedMoment at hm ⊢
  linarith only [hm, h.1, he]

/-- Only the four displayed orders need to be combined before summation. -/
private lemma packet_pos (low : LowDegreeMoments) {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    (hp : DepthDomain a b) {d : ℝ} (hsum : HasSum (fun n => c n * shiftedMoment n (a,b)) d)
    (htail : ∀ n, 10 ≤ n → 0 ≤ shiftedMoment n (a,b))
    (hmid : 0 < c 6 * shiftedMoment 6 (a,b) + c 7 * shiftedMoment 7 (a,b) +
      c 8 * shiftedMoment 8 (a,b) + c 9 * shiftedMoment 9 (a,b)) : 0 < d := by
  have ho : ∀ n ∉ ({6,7,8,9} : Finset ℕ), 0 ≤ c n * shiftedMoment n (a,b) := by
    intro n hn
    apply mul_nonneg (hc n).le
    by_cases h0 : n = 0
    · simp [h0, shiftedMoment, momentAt, familyEnergy, Foundation.depthEnergy]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    by_cases h10 : 10 ≤ n
    · exact htail n h10
    exact low (a,b) hp n (by omega) (by omega)
  refine lt_of_lt_of_le ?_ (sum_le_hasSum _ ho hsum)
  norm_num [Finset.sum_insert]
  linarith only [hmid]

private lemma large_sum (low : LowDegreeMoments) (mix : MomentMixing) (num : n02Spec)
    (hν : gaussianSpectrum V ν) (hp : DepthDomain a b)
    (ha : 1509/10000 ≤ a) (hs : 3739/10000 ≤ a+b) :
    familyEnergy (pullbackPotential V) endpoint <
      familyEnergy (pullbackPotential V) (a,b) := by
  let x := min a (3739/20000)
  let y := 3739/10000 - x
  have hx : x ∈ Icc (1509/10000) (3739/20000) :=
    ⟨le_min ha (by norm_num), min_le_right _ _⟩
  have hxa : x ≤ a := min_le_left _ _
  have hyb : y ≤ b := by
    dsimp only [y, x]
    rcases le_total a (3739/20000) with he | he
    · rw [min_eq_left he]
      linarith
    · rw [min_eq_right he]
      linarith [hp.2.1]
  have hxy : DepthDomain x y := by
    unfold y
    exact ⟨by linarith [hx.1], by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨hx5, hy5, h6, h7, h8, h89⟩ := num.1 x hx
  have hmono := fun n (hn : 6 ≤ n) => moment_mono hp hxy.1 (hxy.1.trans hxy.2.1)
    hxa hyb (.inr hx5) hy5 hn
  have ht : ∀ n, 8 ≤ n → 0 ≤ shiftedMoment n (a,b) := fun n hn =>
    (moment_tail hxy hn (lt_trans (by norm_num) h8) h89).trans (hmono n (by omega))
  obtain ⟨c, hc, hsum, hsq, _, _⟩ := mix V ν hν
  apply sub_pos.mp
  refine packet_pos low hc hp (hsum (a,b) hp) (fun n hn => ht n (by omega)) ?_
  have h78 : c 7 ≤ c 6 + c 8 := by
    apply le_of_sq_le_sq _ (add_nonneg (hc 6).le (hc 8).le)
    nlinarith only [hsq, mul_nonneg (hc 6).le (hc 8).le, sq_nonneg (c 6 - c 8)]
  have m6 := mul_lt_mul_of_pos_left (h6.trans_le (hmono 6 le_rfl)) (hc 6)
  have m7 := mul_lt_mul_of_pos_left (h7.trans_le (hmono 7 (by decide))) (hc 7)
  have m8 := mul_lt_mul_of_pos_left (h8.trans_le (hmono 8 (by decide))) (hc 8)
  have m9 := mul_nonneg (hc 9).le (ht 9 (by decide))
  linarith only [m6, m7, m8, m9, hc 6, hc 8, h78]

private lemma large_product (low : LowDegreeMoments) (mix : MomentMixing) (num : n02Spec)
    (hν : gaussianSpectrum V ν) (hp : DepthDomain a b)
    (ha : a ≤ 151/1000) (hz : 33/1000 ≤ a*b) :
    familyEnergy (pullbackPotential V) endpoint <
      familyEnergy (pullbackPotential V) (a,b) := by
  have h66 : 66/1000 ≤ a := by
    nlinarith only [hz, mul_le_mul_of_nonneg_left hp.2.2 hp.1]
  have hap : 0 < a := by linarith
  let y := (33/1000)/a
  have hyb : y ≤ b := (div_le_iff₀ hap).mpr (by linarith)
  have hay : a ≤ y := (le_div_iff₀ hap).mpr (by nlinarith)
  have hxy : DepthDomain a y := ⟨hap.le, hay, hyb.trans hp.2.2⟩
  obtain ⟨hy5, h6, h7, h8, h9, h910⟩ := num.2 a ⟨h66, ha⟩
  have he : a*y = 33/1000 := mul_div_cancel₀ _ hap.ne'
  have h5 : (1-y)^5 < 2*a*(1+a*y)^5 := by rw [he]; exact hy5
  have hmono := fun n (hn : 6 ≤ n) => moment_mono hp hap.le (hap.le.trans hay)
    le_rfl hyb (.inl rfl) h5 hn
  obtain ⟨c, hc, hsum, _, hc7, hc8⟩ := mix V ν hν
  apply sub_pos.mp
  refine packet_pos low hc hp (hsum (a,b) hp) ?_ ?_
  · intro n hn
    exact (moment_tail hxy (m := 9) (by omega) (lt_trans (by norm_num) h9) h910).trans
      (hmono n (by omega))
  have m6 := mul_lt_mul_of_pos_left (h6.trans_le (hmono 6 le_rfl)) (hc 6)
  have m7 := mul_lt_mul_of_pos_left (h7.trans_le (hmono 7 (by decide))) (hc 7)
  have m8 := mul_lt_mul_of_pos_left (h8.trans_le (hmono 8 (by decide))) (hc 8)
  have m9 := mul_lt_mul_of_pos_left (h9.trans_le (hmono 9 (by decide))) (hc 9)
  linarith only [m6, m7, m8, m9, hc 6, hc 9, hc7, hc8]

/-! The square calibration is not an input of a08Spec. Recover the required
multiplier bound from the support at 6.89. Enclose exp(x/16) by its first
13 series terms with a uniform remainder, then raise to the 16th power. -/

private def expPoly (x : ℝ) := ∑ i ∈ Finset.range 13, (x / 16) ^ i / i.factorial

private lemma exp_enclose {x lo hi a b : ℝ}
    (hx : |x| ≤ 8) (ha : 0 ≤ a) (h₁ : a + 1 / 10 ^ 12 ≤ expPoly x)
    (h₂ : expPoly x ≤ b - 1 / 10 ^ 12) (h₃ : lo ≤ a ^ 16) (h₄ : b ^ 16 ≤ hi) :
    Real.exp x ∈ Icc lo hi := by
  have hu : |x / 16| ≤ 1 / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<16)]; linarith
  have he : |Real.exp (x / 16) - expPoly x| ≤ 1 / 10 ^ 12 := by
    refine (Real.exp_bound (hu.trans (by norm_num)) (n := 13) (by decide)).trans ?_
    have hp := pow_le_pow_left₀ (abs_nonneg _) hu 13
    norm_num [Nat.factorial] at hp ⊢
    linarith
  have hpow : Real.exp x = Real.exp (x / 16) ^ 16 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [hpow]
  exact ⟨h₃.trans (pow_le_pow_left₀ ha (by linarith [(abs_le.mp he).1]) 16),
    (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [(abs_le.mp he).2]) 16).trans h₄⟩

set_option maxHeartbeats 800000 in
private lemma exp_Alo :
    Real.exp (-1.0400858745) ∈ Icc (0.3534243300 : ℝ) 0.3534243310 := by
  apply exp_enclose (a := 0.937062433997) (b := 0.937062434009) <;>
    norm_num [expPoly, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
private lemma exp_Ahi :
    Real.exp (-1.0400858742) ∈ Icc (0.3534243301 : ℝ) 0.3534243311 := by
  apply exp_enclose (a := 0.937062434015) (b := 0.937062434027) <;>
    norm_num [expPoly, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
private lemma exp_Blo :
    Real.exp (0.1570070574) ∈ Icc (1.1700038706 : ℝ) 1.1700038716 := by
  apply exp_enclose (a := 1.009861245863) (b := 1.009861245875) <;>
    norm_num [expPoly, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
private lemma exp_Bhi :
    Real.exp (0.1570070576) ∈ Icc (1.1700038708 : ℝ) 1.1700038718 := by
  apply exp_enclose (a := 1.009861245875) (b := 1.009861245887) <;>
    norm_num [expPoly, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
private lemma exp_Clo :
    Real.exp (-6.5759858852) ∈ Icc (0.0013934310 : ℝ) 0.0013934320 := by
  apply exp_enclose (a := 0.662987516465) (b := 0.662987516477) <;>
    norm_num [expPoly, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
private lemma exp_Chi :
    Real.exp (-6.5759858849) ∈ Icc (0.0013934310 : ℝ) 0.0013934320 := by
  apply exp_enclose (a := 0.662987516478) (b := 0.662987516490) <;>
    norm_num [expPoly, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
private lemma exp_D :
    Real.exp (-3.445) ∈ Icc (0.0319047615 : ℝ) 0.0319047625 := by
  apply exp_enclose (a := 0.806289435349) (b := 0.806289435361) <;>
    norm_num [expPoly, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
private lemma exp_E :
    Real.exp (-6.89) ∈ Icc (0.0010179133 : ℝ) 0.0010179143 := by
  apply exp_enclose (a := 0.650102653559) (b := 0.650102653571) <;>
    norm_num [expPoly, Finset.sum_range_succ, Nat.factorial]

/-- Sampling the square support just to the right of its double root gives
the numerical lower bound on the multiplier used in the thin strip. -/
private lemma alpha_bound {s l : ℝ} (hc : squareCritical s l) (hs : SquareSupport s l) :
    3739/10000 < 2*s + squareAlpha s l/2 := by
  obtain ⟨hsl, hsu⟩ := hc.1
  have ha : gaussian 6.89 (-s) ∈ Icc (0.3534243300 : ℝ) 0.3534243311 := by
    exact ⟨exp_Alo.1.trans (Real.exp_le_exp.mpr (by linarith)),
      (Real.exp_le_exp.mpr (by linarith)).trans exp_Ahi.2⟩
  have hb : gaussian 6.89 (s^2) ∈ Icc (1.1700038706 : ℝ) 1.1700038718 := by
    exact ⟨exp_Blo.1.trans (Real.exp_le_exp.mpr (by nlinarith)),
      (Real.exp_le_exp.mpr (by nlinarith)).trans exp_Bhi.2⟩
  have hd : gaussian 6.89 (2*s^2 - 1) ∈ Icc (0.0013934310 : ℝ) 0.0013934320 := by
    exact ⟨exp_Clo.1.trans (Real.exp_le_exp.mpr (by nlinarith)),
      (Real.exp_le_exp.mpr (by nlinarith)).trans exp_Chi.2⟩
  have hg : gap 6.89 (square s) < -0.00023251 := by
    have he : gap 6.89 (square s) =
        4 * gaussian 6.89 (-s) + 4 * gaussian 6.89 (s^2) + 2 * gaussian 6.89 (2*s^2-1) -
        (6 + 3 * Real.exp (-3.445) + Real.exp (-6.89)) := by
      unfold gap energyAt familyEnergy FivePointMonotone.Foundation.depthEnergy endpoint square
      dsimp only
      unfold gaussian
      norm_num
      ring_nf
    rw [he]
    linarith only [ha.2, hb.2, hd.2, exp_D.1, exp_E.1]
  have hr : radial s 6.89 ∈ Ioo (-0.00023426 : ℝ) 0 := by
    have h₁ := mul_le_mul hsl (add_le_add hb.1 hd.1) (by norm_num) (by linarith)
    have h₂ := mul_le_mul hsu (add_le_add hb.2 hd.2) (by linarith only [hb.1,hd.1]) (by norm_num)
    unfold radial
    constructor <;> linarith only [h₁, h₂, ha.1, ha.2]
  have hsup := (hs 6.89 (by norm_num)).1
  have hα : 0.144 < squareAlpha s l := by
    by_contra! hn
    linarith only [hsup, hg, hr.1, mul_le_mul_of_nonpos_right hn hr.2.le]
  linarith only [hsl, hα]

/-! Integration on the spectrum. The only part outside the positive half-line
that can carry mass is the atom at zero. -/

private lemma spectral_nonneg (hν : gaussianSpectrum V ν) : ∀ᵐ x ∂ν, 0 ≤ x := by
  rw [ae_iff]
  simpa only [not_le, Iio] using hν.1

private lemma ae_nonneg (hν : gaussianSpectrum V ν) {F : ℝ → ℝ}
    (h0 : F 0 = 0) (hF : ∀ x > 0, 0 ≤ F x) : 0 ≤ᵐ[ν] F := by
  filter_upwards [spectral_nonneg hν] with x hx
  rcases hx.eq_or_lt with he | hp
  · exact (he ▸ h0.ge : (0 : ℝ) ≤ F x)
  · exact hF x hp

private lemma positive_integral (hν : gaussianSpectrum V ν) {F : ℝ → ℝ}
    (hi : Integrable F ν) (h0 : F 0 = 0) (hF : ∀ x > 0, 0 < F x) :
    0 < ∫ x, F x ∂ν := by
  refine (integral_pos_iff_support_of_nonneg_ae
    (ae_nonneg hν h0 (fun x hx => (hF x hx).le)) hi).mpr
    (measure_pos_of_superset ?_ hν.2.1)
  exact fun x hx => (hF x hx).ne'

private lemma gauss_int (hν : gaussianSpectrum V ν) (ht : t < 1) :
    Integrable (fun x => gaussian x t) ν := by
  simpa only [pow_zero, one_mul] using hν.2.2.1 t ht 0

private lemma weighted_int (hν : gaussianSpectrum V ν) (ht : t < 1) :
    Integrable (fun x => x * gaussian x t) ν := by
  simpa only [pow_one] using hν.2.2.1 t ht 1

private lemma pair_lt (ha : 0 ≤ a) (ha' : a ≤ 1/2) : 2*a^2-1 < 1 := by
  nlinarith

private lemma add_int {f g : ℝ → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun x => f x + g x) ν := hf.add hg

private lemma sub_int {f g : ℝ → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun x => f x - g x) ν := hf.sub hg

private lemma energy_int (hν : gaussianSpectrum V ν) (hp : DepthDomain a b) :
    Integrable (fun x => energyAt x (a,b)) ν ∧
      (∫ x, energyAt x (a,b) ∂ν) = familyEnergy (pullbackPotential V) (a,b) := by
  obtain ⟨ha, hab, hb⟩ := hp
  have ht1 : -a < 1 := by linarith
  have ht2 : -b < 1 := by linarith
  have ht3 : a*b < 1 := by nlinarith
  have ht4 := pair_lt ha (hab.trans hb)
  have ht5 := pair_lt (ha.trans hab) hb
  have h₁ := (gauss_int hν ht1).const_mul 2
  have h₂ := (gauss_int hν ht2).const_mul 2
  have h₃ := (gauss_int hν ht3).const_mul 4
  have h₄ := gauss_int hν ht4
  have h₅ := gauss_int hν ht5
  refine ⟨((((h₁.add h₂).add h₃).add h₄).add h₅), ?_⟩
  simp only [energyAt, familyEnergy, Foundation.depthEnergy]
  have h₁₂ := add_int h₁ h₂
  have h₁₂₃ := add_int h₁₂ h₃
  rw [integral_add (add_int h₁₂₃ h₄) h₅, integral_add h₁₂₃ h₄,
    integral_add h₁₂ h₃, integral_add h₁ h₂, integral_const_mul, integral_const_mul,
    integral_const_mul, hν.2.2.2 _ ht1, hν.2.2.2 _ ht2, hν.2.2.2 _ ht3, hν.2.2.2 _ ht4,
    hν.2.2.2 _ ht5]

private lemma endpoint_mem : DepthDomain 0 (1/2) := by norm_num [DepthDomain]

private lemma gap_int (hν : gaussianSpectrum V ν) (hp : DepthDomain a b) :
    Integrable (fun x => gap x (a,b)) ν ∧
      (∫ x, gap x (a,b) ∂ν) = familyEnergy (pullbackPotential V) (a,b) -
        familyEnergy (pullbackPotential V) endpoint := by
  obtain ⟨hi, he⟩ := energy_int hν hp
  obtain ⟨hj, hf⟩ := energy_int hν endpoint_mem
  exact ⟨hi.sub hj, (integral_sub hi hj).trans (congrArg₂ (· - ·) he hf)⟩

private lemma gap_zero (p : Param) : gap 0 p = 0 := by
  simp [gap, energyAt, familyEnergy, Foundation.depthEnergy, gaussian]

private lemma radial_int (hν : gaussianSpectrum V ν) (hs : DepthDomain s s) :
    Integrable (fun x => x * radial s x) ν := by
  obtain ⟨ha, _, hb⟩ := hs
  have h₁ := weighted_int hν (show -s < 1 by linarith)
  have h₂ := weighted_int hν (show s^2 < 1 by nlinarith)
  have h₃ := weighted_int hν (pair_lt ha hb)
  refine (h₁.sub ((h₂.add h₃).const_mul (2*s))).congr (Eventually.of_forall ?_)
  intro x
  simp only [radial, Pi.sub_apply, Pi.add_apply]
  ring

private lemma weighted_h_int (hν : gaussianSpectrum V ν) (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    Integrable (fun x => x * h x a) ν := by
  have h₁ := weighted_int hν (show -a < 1 by linarith)
  have h₂ := weighted_int hν (pair_lt ha ha')
  refine ((h₁.const_mul a).sub (h₂.const_mul (2*a^2))).congr (Eventually.of_forall ?_)
  intro x
  simp only [h, Pi.sub_apply]
  ring

private lemma kernel_int (hν : gaussianSpectrum V ν) (hp : DepthDomain a b) (hab : a < b) :
    Integrable (fun x => x * kernel x (a,b)) ν := by
  have h₁ := weighted_h_int hν hp.1 (hp.2.1.trans hp.2.2)
  have h₂ := weighted_h_int hν (hp.1.trans hp.2.1) hp.2.2
  simpa only [kernel, ite_eq_right hab.ne, Pi.sub_apply, ← mul_div_assoc, mul_sub] using
    (h₁.sub h₂).div_const (b-a)

/-- On the two possible atoms, x/l and 1-x/l are the two indicator functions.
Their integrals recover both weights without a separate decomposition of ν. -/
private lemma two_atoms (hν : gaussianSpectrum V ν) (hl : 0 < l)
    (hatoms : ∀ᵐ x ∂ν, x = 0 ∨ x = l) : endpointSpectrum l V := by
  have h₀ : Integrable (fun _ : ℝ => (1 : ℝ)) ν := by
    simpa [gaussian] using gauss_int hν (show (0 : ℝ) < 1 by norm_num)
  have h₁ : Integrable (fun x => x/l) ν := by
    simpa [gaussian] using (weighted_int hν (show (0 : ℝ) < 1 by norm_num)).div_const l
  refine ⟨∫ x, 1-x/l ∂ν, ∫ x, x/l ∂ν, integral_nonneg_of_ae ?_,
    positive_integral hν h₁ (zero_div _) (fun _ hx => div_pos hx hl), ?_⟩
  · filter_upwards [hatoms] with x hx
    rcases hx with rfl | rfl <;> simp [hl.ne']
  intro r hr
  have ht : 1-r/2 < 1 := by linarith
  have hV := hν.2.2.2 _ ht
  rw [pullbackPotential, show 2 - 2*(1-r/2) = r by ring] at hV
  rw [hV, ← integral_mul_const, ← integral_add (sub_int h₀ h₁) (h₁.mul_const _)]
  apply integral_congr_ae
  filter_upwards [hatoms] with x hx
  rcases hx with rfl | rfl <;> simp [distanceGaussian, gaussian, hl.ne']

/-! R08. The Gaussian tangent in the common direction from (s,s) to (a,b).
Strictness follows already from the quadratic remainder of 2b²-1. -/

private lemma gaussian_tangent (x u v : ℝ) :
    gaussian x u * (x*(v-u)+1) ≤ gaussian x v := by
  have ht := Real.add_one_le_exp (x*v - x*u)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at ht
  unfold gaussian
  rwa [mul_comm, mul_sub]

private lemma strict_tangent {x : ℝ} (hx : 0 < x) (ha : s ≤ a) (hb : s < b) :
    0 < gap x (a,b) - gap x (square s) + 2*(a+b-2*s)*(x*radial s x) := by
  have h₁ := gaussian_tangent x (-s) (-a)
  have h₂ := gaussian_tangent x (-s) (-b)
  have h₃ := gaussian_tangent x (s^2) (a*b)
  have h₄ := gaussian_tangent x (2*s^2-1) (2*a^2-1)
  have h₅ := gaussian_tangent x (2*s^2-1) (2*b^2-1)
  have h₆ := mul_nonneg (mul_nonneg (show 0 ≤ gaussian x (s^2) from (Real.exp_pos _).le) hx.le)
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.le))
  have h₇ := mul_pos (show 0 < gaussian x (2*s^2-1) from Real.exp_pos _) hx
  have h₈ := mul_nonneg h₇.le (sq_nonneg (a-s))
  have h₉ := mul_pos h₇ (sq_pos_of_pos (sub_pos.mpr hb))
  simp only [gap, energyAt, familyEnergy, Foundation.depthEnergy, square, radial,
    show s*s = s^2 by ring]
  linear_combination 2 * h₁ + 2 * h₂ + 4 * h₃ + h₄ + h₅ + 4 * h₆ + 2 * h₈ + 2 * h₉

private lemma square_integral (hν : gaussianSpectrum V ν) (hs : DepthDomain s s)
    (hl : 0 < l) (hsp : SquareSupport s l) :
    squareAlpha s l * (∫ x, x * radial s x ∂ν) ≤ ∫ x, gap x (square s) ∂ν ∧
      ((∫ x, gap x (square s) ∂ν) = squareAlpha s l * (∫ x, x * radial s x ∂ν) →
        endpointSpectrum l V) := by
  let F := fun x => gap x (square s) - squareAlpha s l * (x * radial s x)
  have hF : 0 ≤ᵐ[ν] F := by
    apply ae_nonneg hν
    · simp only [F, gap_zero, zero_mul, mul_zero, sub_zero]
    intro x hx
    simpa only [F, mul_assoc] using (hsp x hx).1
  have hg : Integrable (fun x => gap x (square s)) ν := (gap_int hν hs).1
  have hr := (radial_int hν hs).const_mul (squareAlpha s l)
  have hv : (∫ x, F x ∂ν) =
      (∫ x, gap x (square s) ∂ν) - squareAlpha s l * (∫ x, x * radial s x ∂ν) := by
    rw [← integral_const_mul, ← integral_sub hg hr]
  refine ⟨sub_nonneg.mp (hv ▸ integral_nonneg_of_ae hF), ?_⟩
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hF (sub_int hg hr)).mp
    (hv.trans (sub_eq_zero.mpr he))
  apply two_atoms hν hl
  filter_upwards [spectral_nonneg hν, hz] with x hx heq
  rcases hx.eq_or_lt with h0 | hp
  · exact .inl h0.symm
  right
  apply (hsp x hp).2.mp
  simpa only [F, mul_assoc, Pi.zero_apply] using heq

/-- Minimality relative to the critical square forces the radial integral
to be positive. Its contribution to the support bound then rules out p. -/
private lemma short_sum (hν : gaussianSpectrum V ν) (hs : DepthDomain s s)
    (hp : isMinOn (pullbackPotential V) domain (a,b))
    (ha : s ≤ a) (hb : s < b) (hα : 2*(a+b-2*s) < squareAlpha s l)
    (hsupport : squareAlpha s l * (∫ x, x * radial s x ∂ν) ≤ ∫ x, gap x (square s) ∂ν) :
    False := by
  have hpa := gap_int hν (show DepthDomain a b from hp.1)
  have hsq : Integrable (fun x => gap x (square s)) ν ∧
      (∫ x, gap x (square s) ∂ν) = familyEnergy (pullbackPotential V) (square s) -
        familyEnergy (pullbackPotential V) endpoint := gap_int hν hs
  have hr := (radial_int hν hs).const_mul (2*(a+b-2*s))
  have hi := positive_integral hν (add_int (sub_int hpa.1 hsq.1) hr)
    (by simp only [gap_zero, sub_zero, zero_mul, mul_zero, add_zero])
    (fun _ hx => strict_tangent hx ha hb)
  rw [integral_add (sub_int hpa.1 hsq.1) hr, integral_sub hpa.1 hsq.1, integral_const_mul] at hi
  have hle : (∫ x, gap x (a,b) ∂ν) ≤ ∫ x, gap x (square s) ∂ν := by
    rw [hpa.2, hsq.2]
    exact sub_le_sub (hp.2 (square s) hs) le_rfl
  have hT : (∫ x, gap x (a,b) ∂ν) ≤ 0 := by
    rw [hpa.2]
    exact sub_nonpos.mpr (hp.2 endpoint endpoint_mem)
  have hpos : 0 < ∫ x, x * radial s x ∂ν := by
    by_contra! hn
    linarith only [hi, hle, mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2*(a+b-2*s) by linarith) hn]
  linarith only [hi, hT, hsupport, mul_lt_mul_of_pos_right hα hpos]

/-- R11. Integrate the strict support over the positive spectrum. -/
private lemma strip_exclusion (stat : StationarySpectrum) (hν : gaussianSpectrum V ν)
    (hp : isMinOn (pullbackPotential V) domain (a,b)) (hab : a < b)
    (hstrip : DiagonalStripSupport t v) (ha : t ≤ a) (ha' : a ≤ 151/1000)
    (hb : b ≤ 23/100) : False := by
  obtain ⟨_, _, hgap, hk, _⟩ := stat V ν hν (a,b) hp
  let β := boundaryBeta (square t) v - 2*(a+b-2*t)
  have hg := (gap_int hν (show DepthDomain a b from hp.1)).1
  have hi := (kernel_int hν hp.1 hab).const_mul β
  have hpos := positive_integral hν (add_int hg hi)
    (by simp only [gap_zero, zero_mul, mul_zero, add_zero]) (by
      intro x hx
      simpa only [β, mul_assoc] using hstrip (a,b) ha ha' hab hb x hx)
  rw [integral_add hg hi, integral_const_mul, hk hab, mul_zero, add_zero] at hpos
  exact hgap.not_gt hpos

private lemma large_diagonal (repr : SpectralRepresentation) (stat : StationarySpectrum)
    (low : LowDegreeMoments) (mix : MomentMixing) (num : n02Spec)
    (hc : squareCritical s l) (hsp : SquareSupport s l) : LargeDiagonalExclusion s l := by
  rintro V hV ⟨a,b⟩ hp
  obtain ⟨ν, hν⟩ := repr V hV
  have hd : DepthDomain a b := hp.1
  have hs : DepthDomain s s :=
    ⟨by linarith [hc.1.1], le_rfl, by linarith [hc.1.2]⟩
  have hl : 0 < l := by linarith [hc.2.1.1]
  have hmin := hp.2 endpoint endpoint_mem
  have heq : s ≤ a → (a,b) = square s ∧ endpointSpectrum l V := by
    intro ha
    obtain ⟨hsupp, hrigid⟩ := square_integral hν hs hl hsp
    rcases (ha.trans hd.2.1).eq_or_lt with hb | hb
    · have he : a = s := by linarith [hd.2.1]
      subst a
      subst b
      obtain ⟨_, _, hg, _, hr⟩ := stat V ν hν (s,s) hp
      refine ⟨rfl, hrigid (le_antisymm ?_ hsupp)⟩
      rw [hr rfl, mul_zero]
      exact hg
    have hsum : a + b < 3739/10000 := by
      by_contra! hlong
      exact hmin.not_gt (large_sum low mix num hν hd (by linarith [hc.1.1]) hlong)
    exact (short_sum hν hs hp ha hb (by linarith [alpha_bound hc hsp]) hsupp).elim
  have ha : a ≤ s := by
    by_contra! hgt
    exact hgt.ne (congrArg Prod.fst (heq hgt.le).1).symm
  refine ⟨ha, fun he => heq (le_of_eq he.symm), ?_⟩
  change a*b < 33/1000
  by_contra! hz
  exact hmin.not_gt (large_product low mix num hν hd (by linarith [hc.1.2]) hz)

end A08

/-- R07–R11. The two moment comparisons bound the product and the total
depth. Critical Gaussian supports then impose rigidity and the sharper
off-diagonal bound. -/
theorem a08 : a08Spec := by
  intro repr stat low mix num supports s l t v hc ht
  have hlarge := A08.large_diagonal repr stat low mix num hc (supports.1 s l hc)
  refine ⟨hlarge, ?_⟩
  rintro V hV ⟨a,b⟩ hp hab _
  obtain ⟨ν, hν⟩ := repr V hV
  obtain ⟨ha, _, hz⟩ := hlarge V hV (a,b) hp
  change a ≤ s at ha
  change a*b < 33/1000 at hz
  change a < t
  by_contra! hta
  have ha' : a ≤ 151/1000 := by linarith [hc.1.2]
  have hb : b ≤ 23/100 := by
    by_contra! hgt
    have hmin : 14367432065510/10^14 ≤ a := ht.1.1.trans hta
    linarith only [hz, mul_le_mul hmin hgt.le (by norm_num) (by linarith)]
  exact A08.strip_exclusion stat hν hp hab (supports.2 t v ht).2 hta ha' hb

end

end FivePointMonotone.Solutions.PhaseDiagram.Domain
