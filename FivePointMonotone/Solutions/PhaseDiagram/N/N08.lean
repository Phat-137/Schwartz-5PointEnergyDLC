import FivePointMonotone.TaskStatements.PhaseDiagram.Phases
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace FivePointMonotone.Solutions.PhaseDiagram.N

open FivePointMonotone.Foundation FivePointMonotone.PhaseDiagram.Phases
open Set Filter Topology

noncomputable section

variable {n : ℕ} {s : Scales n} {c : Weights n} {i : Index n} {p : DepthPair}

private lemma coeff_mem (hc : c ∈ weightBox n) (i : Index n) :
    coefficient c i ∈ Icc (9 / 10) (11 / 10) := by
  unfold coefficient
  split
  · exact hc _
  · norm_num

private lemma coeff_pos (hc : c ∈ weightBox n) (i : Index n) : 0 < coefficient c i :=
  lt_of_lt_of_le (by norm_num) (coeff_mem hc i).1

private lemma R_pos (s : Scales n) : 0 < base s := Real.exp_pos _

private lemma R_large (s : Scales n) : 4 * s.r ≤ base s := by
  have h : s.r ^ 2 / 2 ≤ base s := by
    simpa [base] using Real.pow_div_factorial_le_exp s.r (by linarith [s.rLarge]) 2
  nlinarith [s.rLarge]

private lemma R_ten (s : Scales n) : 10 ≤ base s := by
  linarith [s.rLarge, R_large s]

private lemma R_one (s : Scales n) : 1 ≤ base s := by linarith [R_ten s]

private lemma hasLow (s : Scales n) (i : Index n) : HasExponent s (low s i) :=
  Or.inr (Or.inl ⟨i, rfl⟩)

private lemma hasHigh (s : Scales n) (i : Index n) : HasExponent s (high s i) :=
  Or.inr (Or.inr ⟨i, rfl⟩)

private lemma exp_large (hs : ScaleEstimates s c) {m : ℝ} (hm : HasExponent s m) :
    2 * base s < m := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, he, _⟩ := hs
  have h : base s ^ 2 ≤ base s ^ 4 := pow_le_pow_right₀ (R_one s) (by decide)
  nlinarith only [R_ten s, h, (he m hm).1]

private lemma exp_pos (hs : ScaleEstimates s c) {m : ℝ} (hm : HasExponent s m) :
    0 < m := lt_trans (by linarith [R_pos s]) (exp_large hs hm)

private lemma factor_bounds (s : Scales n) (i : Index n) :
    1 / 4 ≤ s.alpha i * s.beta i ∧ s.alpha i * s.beta i ≤ 4 := by
  obtain ⟨ha, ha'⟩ := s.alpha_mem i
  obtain ⟨hb, hb'⟩ := s.beta_mem i
  constructor
  · convert mul_le_mul ha hb (by norm_num) (by linarith) using 1
    norm_num
  · convert mul_le_mul ha' hb' (by linarith) (by norm_num) using 1
    norm_num

/-! ### From the comparison of energies to an interior minimum -/

private lemma half_scale (hs : ScaleEstimates s c) {x : ℝ}
    (h : Real.exp (-x) ≤ 2 * upperError s) : s.r / 2 ≤ x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hroot, _⟩ := hs
  have h' : Real.exp (s.r - x) ≤ Real.exp (s.r / 2) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_half]
    change base s * Real.exp (-x) ≤ Real.sqrt (base s)
    apply le_trans _ hroot.le
    unfold upperError at h
    rw [← mul_div_assoc] at h
    rw [mul_comm]
    exact (le_div_iff₀ (R_pos s)).mp h
  linarith only [Real.exp_le_exp.mp h']

/-- The energy bound already controls the common exponential in both derivatives.
Only the coarse upper bound R is needed to exclude every face of the region. -/
private lemma preliminary (hc : c ∈ weightBox n) (hs : ScaleEstimates s c)
    (hr : RegionEstimate s c) (hp : MinimizesOn (energyAt s c) (region s i) p) :
    (scaled s i p).1 ∈ Icc (s.r / 2) (base s) ∧
    (scaled s i p).2 ∈ Icc (s.r / 2) (base s) ∧
    Real.exp (bigExponent s * (p.1 * p.2)) ≤ 2 := by
  obtain ⟨hu, hlt⟩ := hr.2.2.1 i p hp
  have hl := hr.2.2.2.1 i p hp.1 (hu.trans hlt.le)
  obtain ⟨_, _, _, _, _, hED, hD, _, _, _, hprod, _⟩ := id hs
  have h0 : 0 ≤ p.1 := hp.1.1.1
  have h1 : 0 ≤ p.2 := h0.trans hp.1.1.2.1
  have hM := exp_pos hs (m := bigExponent s) (Or.inl rfl)
  have hb : 0 ≤ bigExponent s * (p.1 * p.2) := by positivity
  have he := Real.add_one_le_exp (bigExponent s * (p.1 * p.2))
  have hx₀ := Real.exp_pos (-(scaled s i p).1)
  have hy₀ := Real.exp_pos (-(scaled s i p).2)
  have hcx := mul_le_mul_of_nonneg_right (coeff_mem hc i).1 hx₀.le
  have hx := half_scale hs (x := (scaled s i p).1)
    (by linarith only [hu, hl, hED, hb, he, hx₀, hy₀, hcx])
  have hy := half_scale hs (x := (scaled s i p).2)
    (by linarith only [hu, hl, hED, hb, he, hx₀, hy₀, hcx])
  have hsmall : bigExponent s * (p.1 * p.2) ≤ 1 / 4 := by
    linarith only [hu, hl, hED, he, hD, hx₀, hy₀, hcx]
  have hxy : (scaled s i p).1 * (scaled s i p).2 ≤ base s := by
    calc
      _ = (s.alpha i * s.beta i) * (bigExponent s * (p.1 * p.2)) * base s := by
        simp only [scaled]
        rw [mul_mul_mul_comm, mul_comm (high s i), hprod]
        ring
      _ ≤ 4 * (1 / 4) * base s :=
        mul_le_mul_of_nonneg_right (mul_le_mul (factor_bounds s i).2 hsmall hb
          (by norm_num)) (R_pos s).le
      _ = _ := by ring
  have hx₁ : 1 ≤ (scaled s i p).1 := by linarith only [s.rLarge, hx]
  have hy₁ : 1 ≤ (scaled s i p).2 := by linarith only [s.rLarge, hy]
  refine ⟨⟨hx, (le_mul_of_one_le_right (zero_le_one.trans hx₁) hy₁).trans hxy⟩,
    ⟨hy, (le_mul_of_one_le_left (zero_le_one.trans hy₁) hx₁).trans hxy⟩, ?_⟩
  linarith only [hu, hl, hED, hD, hx₀, hy₀, hcx]

/-- A gap of two powers more than absorbs the scale factors on either side. -/
private lemma power_gap (s : Scales n) {u v : ℕ} {a b : ℝ}
    (ha : a ∈ Icc (1 / 2) 2) (hb : b ∈ Icc (1 / 2) 2) (h : u + 2 ≤ v) :
    base s * (a * base s ^ u) < b * base s ^ v := by
  have h' : base s * a < 1 / 2 * base s ^ 2 := by
    nlinarith only [R_ten s, mul_le_mul_of_nonneg_left ha.2 (R_pos s).le]
  calc
    _ = base s * a * base s ^ u := by ring
    _ < 1 / 2 * base s ^ 2 * base s ^ u :=
      mul_lt_mul_of_pos_right h' (pow_pos (R_pos s) _)
    _ = 1 / 2 * base s ^ (u + 2) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul hb.1 (pow_le_pow_right₀ (R_one s) h)
      (pow_pos (R_pos s) _).le (by linarith [hb.1])

private lemma ordered_powers (s : Scales n) {u v : ℕ} {a b : ℝ}
    (ha : a ∈ Icc (1 / 2) 2) (hb : b ∈ Icc (1 / 2) 2) (h : u + 2 ≤ v) :
    a * base s ^ u < b * base s ^ v :=
  lt_of_le_of_lt (le_mul_of_one_le_left (mul_nonneg (by linarith [ha.1])
    (pow_pos (R_pos s) _).le) (R_one s)) (power_gap s ha hb h)

private lemma region_faces (s : Scales n) (i : Index n) :
    low s i * (1 / base s ^ (4 * (i.val + 1) + 1)) < s.r / 2 ∧
    base s < low s i * (1 / base s ^ (4 * (i.val + 1) - 2)) := by
  have hR := R_pos s
  constructor
  · calc
      _ = s.alpha i / base s := by
        unfold low baseLow
        rw [pow_succ]
        field_simp
      _ ≤ 2 := (div_le_iff₀ hR).mpr (by linarith [(s.alpha_mem i).2, R_one s])
      _ < _ := by linarith [s.rLarge]
  · calc
      base s < 1 / 2 * base s ^ 2 := by nlinarith [R_ten s]
      _ ≤ s.alpha i * base s ^ 2 :=
        mul_le_mul_of_nonneg_right (s.alpha_mem i).1 (sq_nonneg _)
      _ = _ := by
        have heq : base s ^ (4 * (i.val + 1) - 2) * base s ^ 2 =
            base s ^ (4 * (i.val + 1)) := by rw [← pow_add]; congr 1
        unfold low baseLow
        rw [← heq]
        field_simp

private lemma strict_depths (hs : ScaleEstimates s c)
    (hx : (scaled s i p).1 ∈ Icc (s.r / 2) (base s))
    (hy : (scaled s i p).2 ∈ Icc (s.r / 2) (base s)) :
    p ∈ interior (region s i) ∧ 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 / 2 := by
  have hl := exp_pos hs (hasLow s i)
  have hh := exp_pos hs (hasHigh s i)
  have hx₀ : 0 < high s i * p.1 := by
    change 0 < (scaled s i p).1
    linarith [hx.1, s.rLarge]
  have hy₁ : 1 ≤ low s i * p.2 := by
    change 1 ≤ (scaled s i p).2
    linarith [hy.1, s.rLarge]
  have ha : 0 < p.1 := pos_of_mul_pos_right hx₀ hh.le
  have hb : 0 < p.2 := pos_of_mul_pos_right (zero_lt_one.trans_le hy₁) hl.le
  have hab : p.1 < p.2 := by
    apply (mul_lt_mul_iff_right₀ hh).mp
    have hgap : base s * low s i < high s i :=
      power_gap s (s.alpha_mem i) (s.beta_mem i) (by omega)
    calc
      high s i * p.1 ≤ base s := hx.2
      _ ≤ base s * (low s i * p.2) := le_mul_of_one_le_right (R_pos s).le hy₁
      _ = base s * low s i * p.2 := (mul_assoc _ _ _).symm
      _ < _ := mul_lt_mul_of_pos_right hgap hb
  have hb' : p.2 < 1 / 2 := by
    apply (mul_lt_mul_iff_right₀ hl).mp
    apply lt_of_le_of_lt hy.2
    linarith only [exp_large hs (hasLow s i)]
  obtain ⟨h₁, h₂⟩ := region_faces s i
  have hlo := (mul_lt_mul_iff_right₀ hl).mp (h₁.trans_le hy.1)
  have hhi := (mul_lt_mul_iff_right₀ hl).mp (hy.2.trans_lt h₂)
  refine ⟨mem_interior_iff_mem_nhds.mpr ?_, ha, hab, hb'⟩
  have hf : ContinuousAt Prod.fst p := continuous_fst.continuousAt
  have hg : ContinuousAt Prod.snd p := continuous_snd.continuousAt
  filter_upwards [continuousAt_const.eventually_lt hf ha, hf.eventually_lt hg hab,
    hg.eventually_lt continuousAt_const hb', continuousAt_const.eventually_lt hg hlo,
    hg.eventually_lt continuousAt_const hhi] with q h₁ h₂ h₃ h₄ h₅
  exact ⟨⟨h₁.le, h₂.le, h₃.le⟩, h₄.le, h₅.le⟩

private lemma stationary (hp : MinimizesOn (energyAt s c) (region s i) p)
    (hint : p ∈ interior (region s i)) :
    partialA (energyAt s c) p = 0 ∧ partialB (energyAt s c) p = 0 := by
  have hm : IsLocalMin (energyAt s c) p :=
    Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp hint) hp.2
  have h₁ : ContinuousAt (fun a : ℝ => (a, p.2)) p.1 := by fun_prop
  have h₂ : ContinuousAt (fun b : ℝ => (p.1, b)) p.2 := by fun_prop
  exact ⟨(hm.comp_continuous h₁).deriv_eq_zero, (hm.comp_continuous h₂).deriv_eq_zero⟩

/-! ### Compare sums with a single matching summand -/

private def weighted (s : Scales n) (c : Weights n) (f : ℝ → ℝ) : ℝ :=
  f (bigExponent s) + (∑ i, f (low s i)) + ∑ i, coefficient c i * f (high s i)

private lemma weighted_mono (hc : c ∈ weightBox n) {f g : ℝ → ℝ}
    (h : ∀ l, HasExponent s l → f l ≤ g l) : weighted s c f ≤ weighted s c g := by
  unfold weighted
  exact add_le_add (add_le_add (h _ (Or.inl rfl))
    (Finset.sum_le_sum fun i _ => h _ (hasLow s i)))
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ (hasHigh s i))
      (coeff_pos hc i).le)

private lemma weighted_shift (s : Scales n) (c : Weights n) (g : ℝ → ℝ) (d : ℝ) :
    weighted s c (fun l => g l + d) = weighted s c g + totalWeight c * d := by
  simp only [weighted, totalWeight, mul_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Index, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
  ring

private lemma weighted_estimate (hc : c ∈ weightBox n) {f g : ℝ → ℝ} {d : ℝ}
    (h : ∀ l, HasExponent s l → g l ≤ f l ∧ f l ≤ g l + d) :
    weighted s c g ≤ weighted s c f ∧
    weighted s c f ≤ weighted s c g + totalWeight c * d := by
  rw [← weighted_shift]
  exact ⟨weighted_mono hc fun l hl => (h l hl).1, weighted_mono hc fun l hl => (h l hl).2⟩

private lemma low_inj (s : Scales n) : Function.Injective (low s) := by
  suffices StrictMono (low s) from this.injective
  intro i j hij
  change i.val < j.val at hij
  exact ordered_powers s (s.alpha_mem i) (s.alpha_mem j) (by omega)

private lemma high_inj (s : Scales n) : Function.Injective (high s) := by
  suffices StrictAnti (high s) from this.injective
  intro i j hij
  change i.val < j.val at hij
  exact ordered_powers s (s.beta_mem j) (s.beta_mem i) (by omega)

private lemma low_high (s : Scales n) (i j : Index n) : low s i < high s j :=
  ordered_powers s (s.alpha_mem i) (s.beta_mem j) (by omega)

private lemma high_big (s : Scales n) (i : Index n) : high s i < bigExponent s := by
  rw [← one_mul (bigExponent s)]
  exact ordered_powers s (s.beta_mem i) (by norm_num) (by omega)

private lemma low_big (s : Scales n) (i : Index n) : low s i < bigExponent s :=
  (low_high s i i).trans (high_big s i)

private def Single (s : Scales n) (c : Weights n) (m w : ℝ) : Prop :=
  ∀ z : ℝ, weighted s c (fun l => if l = m then z else 0) = w * z

private lemma single_big (s : Scales n) (c : Weights n) : Single s c (bigExponent s) 1 := by
  intro z
  simp [weighted, fun i => (low_big s i).ne, fun i => (high_big s i).ne]

private lemma single_low (s : Scales n) (c : Weights n) (i : Index n) :
    Single s c (low s i) 1 := by
  intro z
  simp [weighted, (low_big s i).ne', (low_inj s).eq_iff, fun j => (low_high s i j).ne']

private lemma single_high (s : Scales n) (c : Weights n) (i : Index n) :
    Single s c (high s i) (coefficient c i) := by
  intro z
  simp [weighted, (high_big s i).ne', (high_inj s).eq_iff, fun j => (low_high s j i).ne,
    mul_ite]

private def slope (s : Scales n) (c : Weights n) (t : ℝ) : ℝ :=
  weighted s c (fun l => l * Real.exp (l * t))

private lemma mixture_deriv (s : Scales n) (c : Weights n) (t : ℝ) :
    HasDerivAt (mixture s c) (slope s c t) t := by
  have term (l : ℝ) : HasDerivAt (fun u => Real.exp (l * u)) (l * Real.exp (l * t)) t := by
    convert! ((hasDerivAt_id' t).const_mul l).exp using 1
    ring
  unfold mixture slope weighted
  refine ((term _).fun_add (HasDerivAt.fun_sum ?_)).fun_add (HasDerivAt.fun_sum ?_)
  · exact fun i _ => term (low s i)
  · exact fun i _ => (term (high s i)).const_mul (coefficient c i)

private lemma slope_estimate (hc : c ∈ weightBox n) (hs : ScaleEstimates s c)
    {m w t d : ℝ} (hsing : Single s c m w) (hd : 0 ≤ d)
    (h : ∀ l, HasExponent s l → l ≠ m → l * Real.exp (l * t) ≤ d) :
    w * (m * Real.exp (m * t)) ≤ slope s c t ∧
    slope s c t ≤ w * (m * Real.exp (m * t)) + totalWeight c * d := by
  unfold slope
  rw [← hsing]
  apply weighted_estimate hc
  intro l hl
  by_cases he : l = m
  · subst l
    simp [hd]
  · simp only [he, ↓reduceIte, zero_add]
    exact ⟨mul_nonneg (exp_pos hs hl).le (Real.exp_pos _).le, h l hl he⟩

/-! ### Bounds for the cross, same-layer and pole terms of the derivative -/

private lemma sum_error (hs : ScaleEstimates s c) {m : ℝ} (hm : 0 ≤ m) :
    totalWeight c * (4 * m / base s ^ 3) ≤ m := by
  have hw : 4 * totalWeight c ≤ base s ^ 3 := by
    have h := le_self_pow₀ (R_one s) (by decide : 3 ≠ 0)
    linarith only [hs.2.2.2.1, R_large s, h]
  rw [← mul_div_assoc, div_le_iff₀ (pow_pos (R_pos s) _)]
  linarith only [mul_le_mul_of_nonneg_right hw hm]

private lemma scaled_error (hs : ScaleEstimates s c) {m : ℝ} (hm : 0 ≤ m) :
    base s * (totalWeight c * (4 * m / base s ^ 4)) ≤ m := by
  have hR := R_pos s
  calc
    _ = totalWeight c * (4 * m / base s ^ 3) := by field_simp
    _ ≤ _ := sum_error hs hm

private lemma cross_slope (hc : c ∈ weightBox n) (hs : ScaleEstimates s c)
    {t : ℝ} (ht : 0 ≤ t) (he : Real.exp (bigExponent s * t) ≤ 2) :
    bigExponent s ≤ slope s c t ∧ slope s c t ≤ 3 * bigExponent s := by
  have hM := exp_pos hs (m := bigExponent s) (Or.inl rfl)
  have hR := R_pos s
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hexp, _⟩ := id hs
  have small (l : ℝ) (hl : HasExponent s l) (hne : l ≠ bigExponent s) :
      l * Real.exp (l * t) ≤ 4 * bigExponent s / base s ^ 3 := by
    have hle := (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (hexp l hl).2.1 ht)).trans he
    calc
      _ ≤ 2 * bigExponent s / base s ^ 3 * 2 :=
        mul_le_mul ((hexp l hl).2.2.1 hne) hle (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  obtain ⟨hl, hu⟩ := slope_estimate hc hs (single_big s c) (by positivity) small
  rw [one_mul] at hl hu
  constructor
  · exact (le_mul_of_one_le_right hM.le (Real.one_le_exp (mul_nonneg hM.le ht))).trans hl
  · linarith only [hu, sum_error hs hM.le, mul_le_mul_of_nonneg_left he hM.le]

private lemma layer_slope (hc : c ∈ weightBox n) (hs : ScaleEstimates s c)
    {m a : ℝ} (hm : HasExponent s m) (ha : a ∈ Icc 0 (1 / 2)) :
    0 ≤ base s * slope s c (2 * a ^ 2 - 1) ∧
    base s * slope s c (2 * a ^ 2 - 1) ≤ m := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hexp, _⟩ := id hs
  have h₁ : 1 ≤ 4 * m := by linarith only [exp_large hs hm, R_ten s]
  have h₂ : 2 * a ^ 2 - 1 ≤ -1 / 2 := by nlinarith [ha.1, ha.2]
  have h (l : ℝ) (hl : HasExponent s l) :
      0 ≤ l * Real.exp (l * (2 * a ^ 2 - 1)) ∧
      l * Real.exp (l * (2 * a ^ 2 - 1)) ≤ 0 + 4 * m / base s ^ 4 := by
    have hl₀ := (exp_pos hs hl).le
    refine ⟨mul_nonneg hl₀ (Real.exp_pos _).le, ?_⟩
    calc
      _ ≤ l * Real.exp (-l / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by linarith only [mul_le_mul_of_nonneg_left h₂ hl₀])) hl₀
      _ ≤ 1 / base s ^ 4 := (hexp l hl).2.2.2.2
      _ ≤ _ := by rw [zero_add]; exact div_le_div_of_nonneg_right h₁ (by positivity)
  have bounds := weighted_estimate hc (s := s) (g := fun _ => 0)
    (f := fun l => l * Real.exp (l * (2 * a ^ 2 - 1))) h
  have hz : weighted s c (fun _ => 0) = 0 := by simp [weighted]
  rw [hz, zero_add] at bounds
  exact ⟨mul_nonneg (R_pos s).le bounds.1,
    (mul_le_mul_of_nonneg_left bounds.2 (R_pos s).le).trans
      (scaled_error hs (exp_pos hs hm).le)⟩

private lemma other_pole (hs : ScaleEstimates s c) {m a : ℝ} (hm : HasExponent s m)
    (hne : m ≠ bigExponent s) (ha : 0 ≤ a) (hx : s.r / 2 ≤ m * a)
    (l : ℝ) (hl : HasExponent s l) (hlm : l ≠ m) :
    l * Real.exp (l * -a) ≤ 4 * m / base s ^ 4 := by
  have hm₀ := exp_pos hs hm
  have hl₀ := exp_pos hs hl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsm, hlg, _, hdec, _⟩ := hs
  have h : l / m * Real.exp (-(l / m * (m * a))) ≤ 4 / base s ^ 4 := by
    rcases lt_or_gt_of_ne hlm with hlt | hgt
    · exact (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans
        (hsm l m hl hm hne hlt)
    · exact (hdec _ _ (hlg l m hl hm hgt) hx).2.trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  calc
    _ = m * (l / m * Real.exp (-(l / m * (m * a)))) := by
      rw [← mul_assoc (l / m), div_mul_cancel₀ _ hm₀.ne', mul_neg, ← mul_assoc,
        mul_div_cancel₀ _ hm₀.ne']
    _ ≤ m * (4 / base s ^ 4) := mul_le_mul_of_nonneg_left h hm₀.le
    _ = _ := by ring

private lemma pole_slope (hc : c ∈ weightBox n) (hs : ScaleEstimates s c)
    {m w a : ℝ} (hm : HasExponent s m) (hne : m ≠ bigExponent s)
    (hsing : Single s c m w) (ha : 0 ≤ a) (hx : s.r / 2 ≤ m * a) :
    m * (w * Real.exp (s.r - m * a)) ≤ base s * slope s c (-a) ∧
    base s * slope s c (-a) ≤ m * (w * Real.exp (s.r - m * a)) + m := by
  have hm₀ := exp_pos hs hm
  have hR := R_pos s
  obtain ⟨hl, hu⟩ := slope_estimate hc hs hsing (by positivity) (other_pole hs hm hne ha hx)
  have he : m * (w * Real.exp (s.r - m * a)) =
      base s * (w * (m * Real.exp (m * -a))) := by
    rw [sub_eq_add_neg, Real.exp_add, mul_neg, base]
    ring
  rw [he]
  refine ⟨mul_le_mul_of_nonneg_left hl hR.le, ?_⟩
  apply (mul_le_mul_of_nonneg_left hu hR.le).trans
  rw [mul_add]
  exact add_le_add le_rfl (scaled_error hs hm₀.le)

/-! ### One stationary equation, used in both coordinate directions -/

private def Balance (s : Scales n) (c : Weights n) (a b : ℝ) : Prop :=
  2 * slope s c (-a) =
    4 * b * slope s c (a * b) + 4 * a * slope s c (2 * a ^ 2 - 1)

private lemma depth_deriv {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t) (a b : ℝ) :
    HasDerivAt (fun t => depthEnergy f t b)
      (-2 * g (-a) + 4 * b * g (a * b) + 4 * a * g (2 * a ^ 2 - 1)) a := by
  have comp {u : ℝ → ℝ} {v : ℝ} (hu : HasDerivAt u v a) :
      HasDerivAt (fun t => f (u t)) (g (u a) * v) a := (hf _).comp a hu
  have hi := hasDerivAt_id' a
  have h₁ := ((comp hi.fun_neg).const_mul 2).add_const (2 * f (-b))
  have h₂ := (comp (hi.mul_const b)).const_mul 4
  have h₃ := comp (((hi.pow 2).const_mul 2).sub_const 1)
  have h := ((h₁.fun_add h₂).fun_add h₃).add_const (f (2 * b ^ 2 - 1))
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul] at h
  refine h.congr_deriv ?_
  ring

private lemma balance_of_deriv (s : Scales n) (c : Weights n) (a b : ℝ)
    (h : deriv (fun t => depthEnergy (mixture s c) t b) a = 0) : Balance s c a b := by
  rw [(depth_deriv (mixture_deriv s c) a b).deriv] at h
  unfold Balance
  linarith only [h]

private lemma balances (ha : partialA (energyAt s c) p = 0)
    (hb : partialB (energyAt s c) p = 0) :
    Balance s c p.1 p.2 ∧ Balance s c p.2 p.1 := by
  have hsym : (fun b => energyAt s c (p.1, b)) =
      (fun b => depthEnergy (mixture s c) b p.1) := by
    funext b
    unfold energyAt familyEnergy depthEnergy
    dsimp only
    rw [mul_comm p.1 b]
    ring
  unfold partialB at hb
  rw [hsym] at hb
  exact ⟨balance_of_deriv _ _ _ _ ha, balance_of_deriv _ _ _ _ hb⟩

private lemma scaled_cross {m k b d : ℝ}
    (hprod : m * k = s.alpha i * s.beta i * (bigExponent s * base s))
    (hb : 0 ≤ b) (hd : bigExponent s ≤ d ∧ d ≤ 3 * bigExponent s) :
    m * (k * b) ≤ 4 * b * (base s * d) ∧
    4 * b * (base s * d) ≤ 48 * (m * (k * b)) := by
  have hR := R_pos s
  have hM : 0 < bigExponent s := pow_pos hR _
  have hMR := mul_nonneg hM.le hR.le
  have hbr := mul_nonneg hb hR.le
  obtain ⟨h₁, h₂⟩ := factor_bounds s i
  have hl : bigExponent s * base s ≤ 4 * (m * k) := by
    rw [hprod]
    linarith only [mul_le_mul_of_nonneg_right h₁ hMR]
  have hu : m * k ≤ 4 * (bigExponent s * base s) := by
    rw [hprod]
    exact mul_le_mul_of_nonneg_right h₂ hMR
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hu hb, mul_le_mul_of_nonneg_left hd.1 hbr]
  · linarith only [mul_le_mul_of_nonneg_right hl hb, mul_le_mul_of_nonneg_left hd.2 hbr]

/-- Multiplying the stationary equation by R avoids division by a small derivative.
The two error terms each cost at most two units after cancelling the exponent m. -/
private lemma balanced_exp (hc : c ∈ weightBox n) (hs : ScaleEstimates s c)
    {m k w a b : ℝ} (hm : HasExponent s m) (hne : m ≠ bigExponent s)
    (hsing : Single s c m w) (hw : w ∈ Icc (9 / 10) (11 / 10))
    (hprod : m * k = s.alpha i * s.beta i * (bigExponent s * base s))
    (ha : a ∈ Icc 0 (1 / 2)) (hb : 0 ≤ b) (hx : s.r / 2 ≤ m * a) (hy : s.r / 2 ≤ k * b)
    (hd : bigExponent s ≤ slope s c (a * b) ∧ slope s c (a * b) ≤ 3 * bigExponent s)
    (heq : Balance s c a b) :
    s.r / 8 ≤ Real.exp (s.r - m * a) ∧ Real.exp (s.r - m * a) ≤ 32 * (k * b) := by
  have hm₀ := exp_pos hs hm
  obtain ⟨hcl, hcu⟩ := scaled_cross hprod hb hd
  obtain ⟨hpl, hpu⟩ := pole_slope hc hs hm hne hsing ha.1 hx
  obtain ⟨hil, hiu⟩ := layer_slope hc hs hm ha
  have hil' := mul_nonneg ha.1 hil
  have hiu' := mul_le_mul ha.2 hiu hil (by norm_num)
  unfold Balance at heq
  have heq' := congrArg (fun z => base s * z) heq
  have hl : k * b ≤ 2 * (w * Real.exp (s.r - m * a)) + 2 := by
    apply (mul_le_mul_iff_right₀ hm₀).mp
    linarith only [hcl, hpu, hil', heq']
  have hu : 2 * (w * Real.exp (s.r - m * a)) ≤ 48 * (k * b) + 2 := by
    apply (mul_le_mul_iff_right₀ hm₀).mp
    linarith only [hcu, hpl, hiu', heq']
  have he := (Real.exp_pos (s.r - m * a)).le
  constructor
  · linarith only [hl, hy, s.rLarge, mul_le_mul_of_nonneg_right hw.2 he]
  · linarith only [hu, hy, s.rLarge, mul_le_mul_of_nonneg_right hw.1 he]

private lemma exp_four : (32 : ℝ) ≤ Real.exp 4 := by
  calc
    (32 : ℝ) ≤ (1 / 4 + 1 : ℝ) ^ 16 := by norm_num
    _ ≤ Real.exp (1 / 4) ^ 16 :=
      pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

private lemma coord_le {r x : ℝ} (hr : 4000 ≤ r) (h : r / 8 ≤ Real.exp (r - x)) :
    x ≤ r := by
  have h₁ : Real.exp 0 ≤ Real.exp (r - x) := by rw [Real.exp_zero]; linarith
  linarith only [Real.exp_le_exp.mp h₁]

private lemma coord_located {r x y : ℝ} (hr : 4000 ≤ r)
    (h : r / 8 ≤ Real.exp (r - x) ∧ Real.exp (r - x) ≤ 32 * y) (hy : y ≤ r) :
    |x - r + Real.log r| ≤ 4 := by
  have hr₀ : 0 < r := by linarith
  have h₁ : Real.exp (r - x) ≤ Real.exp (4 + Real.log r) := by
    rw [Real.exp_add, Real.exp_log hr₀]
    linarith only [h.2, hy, mul_le_mul_of_nonneg_right exp_four hr₀.le]
  have h₂ : Real.exp (Real.log r) ≤ Real.exp (4 + (r - x)) := by
    rw [Real.exp_add, Real.exp_log hr₀]
    linarith only [h.1, hr₀, mul_le_mul_of_nonneg_right exp_four (Real.exp_pos (r - x)).le]
  rw [abs_le]
  constructor <;> linarith only [Real.exp_le_exp.mp h₁, Real.exp_le_exp.mp h₂]

/-- At an interior minimum both scaled coordinates obey the same pair of exponential
bounds. First each is at most r, so the upper bound for its partner is at most 32r. -/
theorem n08 : n08Spec := by
  intro n s c hc hs hr i p hp
  obtain ⟨hx, hy, he⟩ := preliminary hc hs hr hp
  obtain ⟨hint, ha, hab, hb⟩ := strict_depths hs hx hy
  obtain ⟨hA, hB⟩ := stationary hp hint
  refine ⟨hint, ha, hab, hb, hA, hB, ?_⟩
  obtain ⟨h₁, h₂⟩ := balances hA hB
  have hb₀ := ha.trans hab
  have hd := cross_slope hc hs (mul_nonneg ha.le hb₀.le) he
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hprod, _⟩ := id hs
  have hprod' := (mul_comm (high s i) (low s i)).trans (hprod i)
  have ex := balanced_exp hc hs (hasHigh s i) (high_big s i).ne
    (single_high s c i) (coeff_mem hc i) hprod' ⟨ha.le, (hab.trans hb).le⟩ hb₀.le
    hx.1 hy.1 hd h₁
  rw [mul_comm p.1 p.2] at hd
  have ey := balanced_exp hc hs (hasLow s i) (low_big s i).ne
    (single_low s c i) (by norm_num) (hprod i) ⟨hb₀.le, hb.le⟩ ha.le
    hy.1 hx.1 hd h₂
  exact ⟨coord_located s.rLarge ex (coord_le s.rLarge ey.1),
    coord_located s.rLarge ey (coord_le s.rLarge ex.1)⟩

end

end FivePointMonotone.Solutions.PhaseDiagram.N
