import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone.PhaseDiagram.Domain Set

noncomputable section

/-- A change of sign can cross only one of the two ends of the negative block. -/
private lemma two_changes (a : ℕ → ℝ) (r : ℕ) (h0 : a 0 = 0)
    (ha : ∀ n : ℕ, 1 ≤ n → if 6 ≤ n ∧ n ≤ r then a n < 0 else 0 < a n) :
    ¬ MoreThanSignChanges a 2 := by
  have neg : ∀ i, a i < 0 → 6 ≤ i ∧ i ≤ r := by
    intro i hi
    have hi0 : i ≠ 0 := by rintro rfl; exact hi.ne h0
    by_contra h
    specialize ha i (by omega)
    rw [ite_eq_right h] at ha
    exact ha.asymm hi
  have pos : ∀ i, 0 < a i → ¬ (6 ≤ i ∧ i ≤ r) := by
    intro i hi h
    specialize ha i (by omega)
    rw [ite_eq_left h] at ha
    exact ha.asymm hi
  have cross : ∀ i j, i < j → a i * a j < 0 →
      (i < 6 ∧ 6 ≤ j) ∨ (i ≤ r ∧ r < j) := by
    intro i j hij h
    rcases mul_neg_iff.mp h with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · specialize pos i hi
      specialize neg j hj
      omega
    · specialize neg i hi
      specialize pos j hj
      omega
  rintro ⟨f, hf, h⟩
  have h₁ := cross (f 0) (f 1) (hf (by decide)) (h 0)
  have h₂ := cross (f 1) (f 2) (hf (by decide)) (h 1)
  have h₃ := cross (f 2) (f 3) (hf (by decide)) (h 2)
  omega

/-- A nonzero calibrated quotient ensures that both derivatives exist,
and makes the value and the derivative of the shifted support vanish. -/
private lemma calibrated_root (f g : ℝ → ℝ) (l c : ℝ)
    (hf : f l = 0) (hg : g l = 0) (hc : c ≠ 0)
    (hc' : c = -deriv f l / (l * deriv g l)) :
    let F := fun x => Real.exp x * (f x + c * x * g x)
    F l = 0 ∧ deriv F l = 0 := by
  have den : l * deriv g l ≠ 0 := by
    intro h
    exact hc (by rw [hc', h, div_zero])
  have df : deriv f l ≠ 0 := by
    intro h
    exact hc (by rw [hc', h, neg_zero, zero_div])
  have dg := right_ne_zero_of_mul den
  have hdf := (differentiableAt_of_deriv_ne_zero df).hasDerivAt
  have hdg := (differentiableAt_of_deriv_ne_zero dg).hasDerivAt
  have he := (Real.hasDerivAt_exp l).mul (hdf.add (((hasDerivAt_id' l).const_mul c).mul hdg))
  refine ⟨by simp [hf, hg], (he.congr_deriv ?_).deriv⟩
  simp only [Pi.add_apply, Pi.mul_apply, hf, hg, mul_zero, zero_add, add_zero]
  rw [mul_assoc c l, (eq_div_iff den).mp hc', add_neg_cancel, mul_zero]

/-- Apply the power-series criterion after dividing the signed coefficients
by the positive factorial, then remove the positive exponential factor. -/
private lemma support_of_signs (hpow : PowerSeriesSupport) (F : ℝ → ℝ)
    (c : ℕ → ℝ) (r : ℕ) (l : ℝ) (hl : 0 < l)
    (hsum : ∀ t, HasSum (fun n : ℕ => if n = 0 then 0 else c n * t^n / n.factorial)
      (Real.exp t * F t))
    (hsign : ∀ n : ℕ, 1 ≤ n → if 6 ≤ n ∧ n ≤ r then c n < 0 else 0 < c n)
    (hroot : Real.exp l * F l = 0 ∧ deriv (fun t => Real.exp t * F t) l = 0) :
    OnlyPositiveDoubleRootSupport F l := by
  let a := fun n : ℕ => if n = 0 then 0 else c n / (n.factorial : ℝ)
  have h0 : a 0 = 0 := ite_eq_left rfl
  have ha : ∀ n : ℕ, 1 ≤ n → if 6 ≤ n ∧ n ≤ r then a n < 0 else 0 < a n := by
    intro n hn
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    dsimp [a]
    rw [ite_eq_right (by omega : n ≠ 0)]
    specialize hsign n hn
    split <;> rename_i h <;> simp only [h, ↓reduceIte] at hsign
    · exact div_neg_of_neg_of_pos hsign hf
    · exact div_pos hsign hf
  have hs : ∀ t : ℝ, HasSum (fun n : ℕ => a n * t^n) (Real.exp t * F t) := by
    intro t
    refine (hsum t).congr_fun fun n => ?_
    dsimp [a]
    split <;> ring
  have hpos : 0 < a 1 := by simpa using ha 1 le_rfl
  have ht := hpow _ a 1 l hs (fun i hi => by simpa [show i = 0 by omega] using h0)
    hpos (two_changes a r h0 ha) hl hroot.1 hroot.2
  intro t ht'
  obtain ⟨hge, heq⟩ := ht t ht'
  refine ⟨nonneg_of_mul_nonneg_right hge (Real.exp_pos t), ?_⟩
  simpa only [mul_eq_zero, (Real.exp_pos t).ne', false_or] using heq

private lemma moment_formula (n : ℕ) (a b : ℝ) :
    momentAt n (a,b) = 2 * (1-a)^n + 2 * (1-b)^n + 4 * (1+a*b)^n +
      (2*a^2)^n + (2*b^2)^n := by
  simp only [momentAt, familyEnergy, Foundation.depthEnergy, ← sub_eq_add_neg, add_sub_cancel]

private lemma powerSum_eq (n : ℕ) (u v : ℝ) :
    powerSum n u v = ∑ j ∈ Finset.range n, u^j * v^(n - 1 - j) := by
  rw [geom_sum₂_comm]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma powerSum_self (n : ℕ) (u : ℝ) :
    powerSum n u u = n * u^(n-1) := by
  rw [powerSum_eq, geom_sum₂_self]

private lemma kernel_square (n : ℕ) (s : ℝ) :
    momentKernel n (square s) =
      s * ((↑(n-1) : ℝ) * (1-s)^(n-2)) - (1-s)^(n-1) +
        4*s*(n*(2*s^2)^(n-1)) := by
  simp only [momentKernel, square, powerSum_self, Nat.sub_sub]
  ring

private lemma kernel_diag (s x : ℝ) :
    kernel x (square s) = k x s := by
  simp [kernel, square]

private lemma square_triangle {s : ℝ} (hs : 0 < s) (hs' : s < 1/2) :
    triangle (square s) := ⟨hs.le, le_rfl, hs'.le⟩

/-- The cross term alone eventually exceeds the endpoint moment. -/
private lemma shifted_tail {s : ℝ} (hs : s < 1/2)
    (h20 : 6 + 3 * (1/2 : ℝ)^20 < 4 * (1+s^2)^20)
    {n : ℕ} (hn : 20 ≤ n) : 0 < shiftedMoment n (square s) := by
  have hend : momentAt n endpoint = 6 + 3 * (1/2 : ℝ)^n := by
    rw [endpoint, moment_formula]
    norm_num [zero_pow (show n ≠ 0 by omega)]
    ring
  have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hn
  have hmono := pow_le_pow_right₀ (by nlinarith [sq_nonneg s] : 1 ≤ 1+s^2) hn
  have hu : 0 ≤ (1-s)^n := pow_nonneg (by linarith) n
  have hv : 0 ≤ (2*s^2)^n := by positivity
  rw [shiftedMoment, hend, square, moment_formula, ← sq]
  linarith

private lemma radial_tail {s : ℝ} (hs : 0 < s) (hs' : s < 1/2)
    (h19 : 1 < 2*s*((1+s^2)/(1-s))^19)
    {n : ℕ} (hn : 20 ≤ n) : radialMoment n s < 0 := by
  have hu : 0 < 1-s := by linarith
  have hr : 1 ≤ (1+s^2)/(1-s) := by
    rw [le_div_iff₀ hu]
    nlinarith [sq_nonneg s]
  have hlt := h19.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hr (show 19 ≤ n - 1 by omega)) (by positivity))
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity), one_mul] at hlt
  unfold radialMoment
  linarith [show 0 ≤ 2*s*(2*s^2)^(n-1) by positivity]

private lemma kernel_tail {s : ℝ} (hs : 0 < s) (hs' : s < 1/2)
    (h20 : 1 < 20*s) {n : ℕ} (hn : 20 ≤ n) : 0 < momentKernel n (square s) := by
  have hn' : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (↑n*s-1) * (1-s)^(n-2) :=
    mul_pos (by nlinarith) (pow_pos (by linarith) _)
  have hnonneg : 0 ≤ 4*s*(n*(2*s^2)^(n-1)) := by positivity
  rw [kernel_square, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hu : (1-s)^(n-1) = (1-s)^(n-2) * (1-s) := by
    rw [← pow_succ, show n-2+1 = n-1 by omega]
  rw [hu]
  linarith

/-- The square and diagonal calibrations have one negative block each.
The two positive tails use different corrections to the same moment. -/
private lemma square_support (hpow : PowerSeriesSupport) (hexp : PolynomialExpansion)
    {s l : ℝ} (hcrit : squareCritical s l) (hcal : SquareCalibration s l) :
    SquareSupport s l := by
  obtain ⟨⟨hs₁, hs₂⟩, ⟨hl₁, _⟩, hrad, hgap⟩ := hcrit
  obtain ⟨hα, _, hhead, h20, h19, _⟩ := hcal
  have hs : 0 < s := by linarith
  have hs' : s < 1/2 := by linarith
  have hl : 0 < l := by linarith
  let α := squareAlpha s l
  let c := fun n : ℕ => shiftedMoment n (square s) - α * n * radialMoment n s
  refine support_of_signs hpow _ c 10 l hl ?_ ?_ ?_
  · intro t
    have hg := hexp.1 (square s) 0 t (square_triangle hs hs')
    simp only [coeff, zero_mul, add_zero] at hg
    have hr := (hexp.2 s t).mul_left α
    have hsum := hg.sub hr
    rw [show Real.exp t * gap t (square s) - α * (Real.exp t * t * radial s t) =
      Real.exp t * (gap t (square s) - α * t * radial s t) by ring] at hsum
    refine hsum.congr_fun fun n => ?_
    dsimp only [c]
    split <;> ring
  · intro n hn
    by_cases h : n ≤ 19
    · exact hhead n hn h
    have hn20 : 20 ≤ n := by omega
    rw [ite_eq_right (by omega : ¬ (6 ≤ n ∧ n ≤ 10))]
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg
      (mul_pos hα (by positivity : (0 : ℝ) < n)) (radial_tail hs hs' h19 hn20)).trans
        (shifted_tail hs' h20 hn20))
  · have hroot := calibrated_root (fun x => gap x (square s)) (radial s) l (-α)
      hgap hrad (neg_ne_zero.mpr hα.ne') (by rw [neg_div]; rfl)
    simpa only [neg_mul, ← sub_eq_add_neg] using hroot

private lemma diagonal_support (hpow : PowerSeriesSupport) (hexp : PolynomialExpansion)
    {s l : ℝ} (hcrit : diagonalCritical s l) (hcal : DiagonalCalibration s l) :
    DiagonalSupport s l := by
  obtain ⟨⟨hs₁, hs₂⟩, ⟨hl₁, _⟩, hk, hgap⟩ := hcrit
  obtain ⟨hβ, _, hhead, h20s, h20, _⟩ := hcal
  have hs : 0 < s := by linarith
  have hs' : s < 1/2 := by linarith
  have hl : 0 < l := by linarith
  let β := boundaryBeta (square s) l
  refine support_of_signs hpow _ (fun n => coeff n (square s) β) 9 l hl ?_ ?_ ?_
  · intro t
    simpa only [kernel_diag] using hexp.1 (square s) β t (square_triangle hs hs')
  · intro n hn
    by_cases h : n ≤ 19
    · exact hhead n hn h
    have hn20 : 20 ≤ n := by omega
    rw [ite_eq_right (by omega : ¬ (6 ≤ n ∧ n ≤ 9))]
    exact add_pos (shifted_tail hs' h20 hn20) (mul_pos
      (mul_pos hβ (by positivity : (0 : ℝ) < n)) (kernel_tail hs hs' h20s hn20))
  · exact calibrated_root (fun x => gap x (square s)) (fun x => k x s) l β hgap hk hβ.ne'
      (by simp only [β, boundaryBeta, kernel_diag])

private lemma mono_of_pos {f : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, 0 < deriv f x) : StrictMonoOn f (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ (fun x hx => hd x (interior_subset hx))
  intro x hx
  exact (differentiableAt_of_deriv_ne_zero (hd x hx).ne').continuousAt.continuousWithinAt

/-- Traverse the ordered region first in the second coordinate, then in
the first. Only the second leg is allowed to have zero length. -/
private lemma strip_head {s a b : ℝ} {G : Param → ℝ}
    (ha : s ≤ a) (ha' : a ≤ 151/1000) (hab : a < b) (hb : b ≤ 23/100)
    (hd : ∀ p : Param, s ≤ p.1 → p.1 ≤ 151/1000 → p.1 ≤ p.2 → p.2 ≤ 23/100 →
      0 < dA G p ∧ 0 < dB G p) :
    G (square s) < G (a,b) := by
  have hsb := ha.trans_lt hab
  have hv : StrictMonoOn (fun t => G (s,t)) (Icc s b) :=
    mono_of_pos fun t ht => (hd (s,t) le_rfl (ha.trans ha') ht.1 (ht.2.trans hb)).2
  have hh : StrictMonoOn (fun t => G (t,b)) (Icc s a) :=
    mono_of_pos fun t ht => (hd (t,b) ht.1 (ht.2.trans ha') (ht.2.trans hab.le) hb).1
  exact (hv (left_mem_Icc.mpr hsb.le) (right_mem_Icc.mpr hsb.le) hsb).trans_le
    (hh.monotoneOn (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha) ha)

private lemma first_coeff (a b β : ℝ) :
    coeff 1 (a,b) β = 2 * (a+b-1/2)^2 + β * (2*(a+b)-1) := by
  norm_num [coeff, shiftedMoment, endpoint, moment_formula, momentKernel, powerSum]
  ring

private lemma strip_first {s a b β : ℝ}
    (ha : s ≤ a) (hab : a < b) (hβ : 0 < β - 2*(a+b-2*s)) :
    coeff 1 (square s) β < coeff 1 (a,b) (β - 2*(a+b-2*s)) := by
  have hd : 0 < a+b-2*s := by linarith
  rw [square, first_coeff, first_coeff]
  linarith [mul_pos hd (by linarith : 0 < β - (a+b-2*s))]

/-- One geometric majorant controls all losses in the high coefficients.
From order 32 on the factor n² is absorbed by the decay of (43/50)ⁿ. -/
private lemma quadratic_decay {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 43/50)
    {n : ℕ} (hn : 32 ≤ n) : (n : ℝ)^2 * u^(n-3) ≤ 13 := by
  induction n, hn using Nat.le_induction with
  | base =>
    calc
      _ ≤ (32 : ℝ)^2 * (43/50 : ℝ)^(32-3 : ℕ) := by push_cast; gcongr
      _ ≤ _ := by norm_num
  | succ n hn ih =>
    have hn' : (32 : ℝ) ≤ n := by exact_mod_cast hn
    have hd : ((n : ℝ)+1)^2 * u ≤ (n : ℝ)^2 := by
      calc
        _ ≤ ((n : ℝ)+1)^2 * (43/50) := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg ((n : ℝ)-32)]
    rw [Nat.cast_succ, show n + 1 - 3 = n - 3 + 1 by omega, pow_succ]
    calc
      _ = (((n : ℝ)+1)^2 * u) * u^(n-3) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hd (by positivity)).trans ih

private lemma upper_tail_bounds {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 43/50)
    (hv : 0 ≤ v) (hv' : v ≤ 1/10) {n : ℕ} (hn : 32 ≤ n) :
    u^(n-1) ≤ 1/100 ∧
    (↑(n-1) : ℝ) * u^(n-2) ≤ 7/20 ∧
    (↑(n-1) : ℝ) * (↑(n-2) : ℝ) * u^(n-3) ≤ 13 ∧
    (n : ℝ) * v^(n-1) ≤ 1/100 := by
  have hn' : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hqu := quadratic_decay hu hu' hn
  have hqv := quadratic_decay hv (by linarith) hn
  have h₁ : u^(n-1) = u^(n-3) * u^2 := by rw [← pow_add, show n-3+2 = n-1 by omega]
  have h₂ : u^(n-2) = u^(n-3) * u := by rw [← pow_succ, show n-3+1 = n-2 by omega]
  have h₃ : v^(n-1) = v^(n-3) * v^2 := by rw [← pow_add, show n-3+2 = n-1 by omega]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : (32:ℝ)^2 * u^(n-1) ≤ 13 * (43/50)^2 := by
      rw [h₁, ← mul_assoc]
      calc
        _ ≤ ((n : ℝ)^2 * u^(n-3)) * u^2 := by gcongr
        _ ≤ _ := by gcongr
    linarith
  · have h : 32 * ((↑(n-1) : ℝ) * u^(n-2)) ≤ 13 * (43/50) := by
      rw [h₂, ← mul_assoc, ← mul_assoc]
      calc
        _ ≤ (((n : ℝ) * n) * u^(n-3)) * u := by gcongr; omega
        _ ≤ _ := by rw [← sq]; gcongr
    linarith
  · apply le_trans _ hqu
    rw [sq]
    gcongr <;> omega
  · have h : 32 * ((n : ℝ) * v^(n-1)) ≤ 13 * (1/10)^2 := by
      rw [h₃, ← mul_assoc, ← mul_assoc]
      calc
        _ ≤ (((n : ℝ) * n) * v^(n-3)) * v^2 := by gcongr
        _ ≤ _ := by rw [← sq]; gcongr
    linarith

private lemma powerSum_mono (n : ℕ) {x y u v : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxu : x ≤ u) (hyv : y ≤ v) :
    powerSum n x y ≤ powerSum n u v := by
  unfold powerSum
  have hu := hx.trans hxu
  gcongr

private lemma pow_loss (n : ℕ) {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    x^n - y^n ≤ n * x^(n-1) * (x-y) := by
  rw [← geom_sum₂_mul, ← powerSum_eq, ← powerSum_self]
  exact mul_le_mul_of_nonneg_right
    (powerSum_mono n (hy.trans h) hy le_rfl h) (sub_nonneg.mpr h)

private lemma pow_gain (n : ℕ) {x y : ℝ} (hy : 1 ≤ y) (h : y ≤ x) :
    n * (x-y) ≤ x^n - y^n := by
  have hm := powerSum_mono n (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1)
    (hy.trans h) hy
  rw [powerSum_self, one_pow, mul_one] at hm
  rw [← geom_sum₂_mul, ← powerSum_eq]
  exact mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h)

/-- Both apex terms can decrease, but their losses are small compared with
the gain in the four cross terms. The remaining two terms are increasing. -/
private lemma moment_gain {n : ℕ} {s a b : ℝ}
    (hs : 7/50 ≤ s) (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ 23/100)
    (hu : (1-s)^(n-1) ≤ 1/100) :
    n * (a+b-2*s) * (27/50) ≤ shiftedMoment n (a,b) - shiftedMoment n (square s) := by
  have hs0 : 0 ≤ s := by linarith
  have hsb := ha.trans hab
  have ha0 := hs0.trans ha
  have loss : ∀ x, s ≤ x → x ≤ b →
      (1-s)^n - (1-x)^n ≤ n * (1/100) * (x-s) := by
    intro x hx hx'
    have h := pow_loss n (x := 1-s) (y := 1-x) (by linarith) (by linarith)
    rw [show 1-s - (1-x) = x-s by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)) (sub_nonneg.mpr hx))
  have hprod : (7/50) * (a+b-2*s) ≤ 1+a*b - (1+s*s) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hsb),
      mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ a+b-2*s by linarith)]
  have hcross : (n : ℝ) * (7/50 * (a+b-2*s)) ≤ (1+a*b)^n - (1+s*s)^n := by
    refine (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg n)).trans
      (pow_gain n (by nlinarith) ?_)
    gcongr
  have ha₂ : (2*s^2)^n ≤ (2*a^2)^n := by gcongr
  have hb₂ : (2*s^2)^n ≤ (2*b^2)^n := by gcongr
  unfold shiftedMoment
  rw [square, moment_formula n a b, moment_formula n s s]
  linarith only [loss a ha hab, loss b hsb le_rfl, hcross, ha₂, hb₂]

private lemma kernel_upper {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 3/20)
    (hu : (↑(n-1) : ℝ) * (1-s)^(n-2) ≤ 7/20)
    (hv : (n : ℝ) * (2*s^2)^(n-1) ≤ 1/100) :
    momentKernel n (square s) ≤ 3/50 := by
  have hnonneg : 0 ≤ (1-s)^(n-1) := pow_nonneg (by linarith) _
  rw [kernel_square]
  linarith [mul_le_mul_of_nonneg_left hu hs, mul_le_mul_of_nonneg_left hv hs]

/-- In the first divided difference both inputs are at least
1-s-(a+b-2s). Comparing with this smaller diagonal sum bounds the entire
loss, without needing partial derivatives of a high-degree polynomial. -/
private lemma kernel_loss {n : ℕ} {s a b : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 3/20) (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ 23/100)
    (hu : (↑(n-1) : ℝ) * (↑(n-2) : ℝ) * (1-s)^(n-3) ≤ 13) :
    momentKernel n (square s) - momentKernel n (a,b) ≤ 2*(a+b-2*s) := by
  let t := 1-s-(a+b-2*s)
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hd : 0 ≤ a+b-2*s := by linarith
  have ha0 := hs.trans ha
  have hsb := ha.trans hab
  have hsmall : s * ((↑(n-1) : ℝ) * t^(n-2)) ≤
      a * powerSum (n-1) (1-a) (1-b) := by
    have h := powerSum_mono (n-1) ht ht (by dsimp [t]; linarith : t ≤ 1-a)
      (by dsimp [t]; linarith : t ≤ 1-b)
    rw [powerSum_self, Nat.sub_sub] at h
    exact mul_le_mul ha h (by positivity) ha0
  have hlarge : 4*s*(n*(2*s^2)^(n-1)) ≤
      2*(a+b)*powerSum n (2*a^2) (2*b^2) := by
    have h := powerSum_mono n (by positivity : 0 ≤ 2*s^2) (by positivity : 0 ≤ 2*s^2)
      (by gcongr : 2*s^2 ≤ 2*a^2) (by gcongr : 2*s^2 ≤ 2*b^2)
    rw [powerSum_self] at h
    exact mul_le_mul (by linarith) h (by positivity) (by linarith)
  have hneg := pow_le_pow_left₀ (by linarith : 0 ≤ 1-b)
    (by linarith : 1-b ≤ 1-s) (n-1)
  have hdrop := pow_loss (n-2) ht (by dsimp [t]; linarith : t ≤ 1-s)
  rw [Nat.sub_sub, show 1-s-t = a+b-2*s by dsimp [t]; ring] at hdrop
  have hu0 : 0 ≤ 1-s := by linarith
  have hbound : s * (↑(n-1) : ℝ) * ((1-s)^(n-2) - t^(n-2)) ≤ 2*(a+b-2*s) := by
    calc
      _ ≤ s * (↑(n-1) : ℝ) * ((↑(n-2) : ℝ) * (1-s)^(n-3) * (a+b-2*s)) :=
        mul_le_mul_of_nonneg_left hdrop (by positivity)
      _ = s * ((↑(n-1) : ℝ) * (↑(n-2) : ℝ) * (1-s)^(n-3)) * (a+b-2*s) := by ring
      _ ≤ (3/20) * 13 * (a+b-2*s) := by gcongr
      _ ≤ _ := by linarith
  rw [kernel_square, momentKernel]
  dsimp only
  linarith only [hsmall, hlarge, hneg, hbound]

/-- The moment gain is at least 0.54 nδ. The change in the correction
costs at most 0.52 nδ, with δ = a+b-2s. -/
private lemma strip_tail {n : ℕ} {s a b β : ℝ}
    (hs : 7/50 ≤ s) (hs' : s ≤ 3/20)
    (ha : s ≤ a) (hab : a < b) (hb : b ≤ 23/100)
    (hβ : β ≤ 198/1000) (hβ' : 0 < β - 2*(a+b-2*s)) (hn : 32 ≤ n) :
    coeff n (square s) β < coeff n (a,b) (β - 2*(a+b-2*s)) := by
  have hs0 : 0 ≤ s := by linarith
  have hd : 0 < a+b-2*s := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := upper_tail_bounds
    (by linarith : 0 ≤ 1-s) (by linarith) (by positivity : 0 ≤ 2*s^2) (by nlinarith) hn
  have hm := moment_gain hs ha hab.le hb h₁
  have hk := kernel_upper hs0 hs' h₂ h₄
  have hl := kernel_loss hs0 hs' ha hab.le hb h₃
  have hc : β * momentKernel n (square s) - (β-2*(a+b-2*s)) * momentKernel n (a,b) ≤
      13/25 * (a+b-2*s) := by
    have h₅ := mul_le_mul_of_nonneg_left hl hβ'.le
    have h₆ := mul_le_mul_of_nonneg_right
      (show β - 2*(a+b-2*s) ≤ 1/5 by linarith) hd.le
    have h₇ := mul_le_mul_of_nonneg_left hk hd.le
    linarith only [h₅, h₆, h₇]
  unfold coeff
  linarith only [hm, mul_le_mul_of_nonneg_left hc hn0.le, mul_pos hn0 hd]

private lemma strip_support (hexp : PolynomialExpansion)
    {s l : ℝ} (hcrit : diagonalCritical s l) (hcal : DiagonalCalibration s l)
    (hsup : DiagonalSupport s l) : DiagonalStripSupport s l := by
  obtain ⟨⟨hs₁, hs₂⟩, _⟩ := hcrit
  obtain ⟨_, hβ, _, _, _, hrect⟩ := hcal
  have hs : 7/50 ≤ s := by linarith
  have hs' : s ≤ 3/20 := by linarith
  have hs0 : 0 < s := by linarith
  rintro ⟨a,b⟩ ha ha' hab hb x hx
  dsimp only at ha ha' hab hb ⊢
  let β := boundaryBeta (square s) l
  let B := fun p : Param => β - 2*(p.1+p.2-2*s)
  have hB : 0 < B (a,b) := (hrect (a,b) ha ha' hab.le hb).1
  have hc : ∀ n : ℕ, 1 ≤ n →
      coeff n (square s) β < coeff n (a,b) (B (a,b)) := by
    intro n hn
    by_cases h1 : n = 1
    · subst n
      exact strip_first ha hab hB
    by_cases h31 : n ≤ 31
    · let G := fun p => coeff n p (B p)
      have hmono := strip_head (G := G) ha ha' hab hb
        (fun p h₁ h₂ h₃ h₄ => (hrect p h₁ h₂ h₃ h₄).2 n (by omega) h31)
      have hsq : B (square s) = β := by simp only [B, square]; ring
      simpa only [G, hsq] using hmono
    · exact strip_tail hs hs' ha hab hb hβ hB (by omega)
  have hq := hexp.1 (square s) β x (square_triangle hs0 (by linarith))
  have hp := hexp.1 (a,b) (B (a,b)) x (show triangle (a,b) from
    ⟨hs0.le.trans ha, hab.le, by dsimp; linarith⟩)
  have hlt : Real.exp x * (gap x (square s) + β * x * kernel x (square s)) <
      Real.exp x * (gap x (a,b) + B (a,b) * x * kernel x (a,b)) := by
    refine hasSum_lt (i := 1) ?_ ?_ hq hp
    · intro n
      dsimp only
      split
      · exact le_rfl
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (hc n (by omega)).le (by positivity)) (by positivity)
    · simpa only [one_ne_zero, ↓reduceIte, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
        using mul_lt_mul_of_pos_right (hc 1 le_rfl) hx
  rw [kernel_diag] at hlt
  exact (hsup x hx).1.trans_lt (lt_of_mul_lt_mul_left hlt (Real.exp_pos x).le)

theorem a07 : a07Spec := by
  intro hpow hexp h01 h03
  constructor
  · exact fun s l h => square_support hpow hexp h (h01.2 s l h)
  · intro s l h
    have hcal := h03.2 s l h
    have hsup := diagonal_support hpow hexp h hcal
    exact ⟨hsup, strip_support hexp h hcal hsup⟩

end

end FivePointMonotone.Solutions.PhaseDiagram.Domain
