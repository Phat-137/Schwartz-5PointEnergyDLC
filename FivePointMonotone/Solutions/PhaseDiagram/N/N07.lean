import FivePointMonotone.TaskStatements.PhaseDiagram.Phases
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# N07: energy comparison on separated regions

The argument uses only the fixed `ScaleEstimates` premise.  It establishes
compactness and attainment, estimates the explicit trial point, retains the
matching exponential terms for the regional lower bound, and then excludes
the first, intermediate, and final gaps between the regions.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.N

open Set FivePointMonotone.Foundation FivePointMonotone.Main
open FivePointMonotone.PhaseDiagram.Phases
open scoped BigOperators

noncomputable section

variable {n : ℕ}

private lemma base_pos (s : Scales n) : 0 < base s := Real.exp_pos _

private lemma one_lt_base (s : Scales n) : 1 < base s := by
  exact Real.one_lt_exp_iff.mpr (lt_of_lt_of_le (by norm_num) s.rLarge)

private lemma two_lt_base (s : Scales n) : 2 < base s := by
  have h := Real.add_one_le_exp s.r
  change 2 < Real.exp s.r
  linarith [s.rLarge]

private lemma region_lower_le_upper (s : Scales n) (i : Index n) :
    1 / base s ^ (4 * (i.val + 1) + 1) ≤
      1 / base s ^ (4 * (i.val + 1) - 2) := by
  apply one_div_le_one_div_of_le (pow_pos (base_pos s) _)
  exact pow_le_pow_right₀ (one_lt_base s).le (by omega)

private lemma region_upper_lt_half (s : Scales n) (i : Index n) :
    1 / base s ^ (4 * (i.val + 1) - 2) < 1 / 2 := by
  apply one_div_lt_one_div_of_lt (by norm_num)
  calc
    2 < base s := two_lt_base s
    _ ≤ base s ^ (4 * (i.val + 1) - 2) :=
      le_self_pow₀ (one_lt_base s).le (by omega)

private lemma compact_depthSet : IsCompact depthSet := by
  have hclosed : IsClosed depthSet := by
    change IsClosed {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 / 2}
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  apply (isCompact_Icc.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ) (1 / 2)))).of_isClosed_subset hclosed
  intro p hp
  change (0 ≤ p.1 ∧ p.1 ≤ 1 / 2) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 / 2
  rcases hp with ⟨ha, hab, hb⟩
  exact ⟨⟨ha, hab.trans hb⟩, ha.trans hab, hb⟩

private lemma compact_region (s : Scales n) (i : Index n) : IsCompact (region s i) := by
  change IsCompact (depthSet ∩ Prod.snd ⁻¹' Icc _ _)
  apply compact_depthSet.inter_right
  exact isClosed_Icc.preimage continuous_snd

private lemma nonempty_region (s : Scales n) (i : Index n) : (region s i).Nonempty := by
  refine ⟨(0, 1 / base s ^ (4 * (i.val + 1) + 1)), ?_⟩
  refine ⟨⟨le_rfl, ?_, ?_⟩, le_rfl, region_lower_le_upper s i⟩
  · exact le_of_lt (one_div_pos.mpr (pow_pos (base_pos s) _))
  · exact (region_lower_le_upper s i).trans (region_upper_lt_half s i).le

private lemma continuous_mixture (s : Scales n) (c : Weights n) : Continuous (mixture s c) := by
  unfold mixture
  fun_prop

private lemma continuous_energyAt (s : Scales n) (c : Weights n) : Continuous (energyAt s c) := by
  have h := continuous_mixture s c
  unfold energyAt familyEnergy depthEnergy
  fun_prop

private lemma region_minimizer_exists (s : Scales n) (c : Weights n) (i : Index n) :
    ∃ p, MinimizesOn (energyAt s c) (region s i) p := by
  obtain ⟨p, hp, hmin⟩ := (compact_region s i).exists_isMinOn
    (nonempty_region s i) (continuous_energyAt s c).continuousOn
  exact ⟨p, hp, hmin⟩

private lemma regions_disjoint (s : Scales n) (i j : Index n) (hij : i ≠ j) :
    Disjoint (region s i) (region s j) := by
  wlog h : i < j generalizing i j
  · exact (this j i hij.symm (lt_of_le_of_ne (le_of_not_gt h) hij.symm)).symm
  refine disjoint_left.mpr ?_
  intro p hp hq
  have hgap : 1 / base s ^ (4 * (j.val + 1) - 2) <
      1 / base s ^ (4 * (i.val + 1) + 1) := by
    apply one_div_lt_one_div_of_lt (pow_pos (base_pos s) _)
    exact pow_lt_pow_right₀ (one_lt_base s) (by change i.val < j.val at h; omega)
  exact (not_lt_of_ge (hp.2.1.trans hq.2.2)) hgap

private lemma coefficient_bounds (c : Weights n) (hc : c ∈ weightBox n) (i : Index n) :
    9 / 10 ≤ coefficient c i ∧ coefficient c i ≤ 11 / 10 := by
  unfold coefficient
  split_ifs with h
  · exact hc _
  · norm_num

private lemma coefficient_pos (c : Weights n) (hc : c ∈ weightBox n) (i : Index n) :
    0 < coefficient c i := by
  linarith [(coefficient_bounds c hc i).1]

private lemma exponential_energy_nonneg (l : ℝ) (p : DepthPair) :
    0 ≤ familyEnergy (fun t => Real.exp (l * t)) p := by
  unfold familyEnergy depthEnergy
  positivity

private lemma familyEnergy_add (f g : ℝ → ℝ) (p : DepthPair) :
    familyEnergy (fun t => f t + g t) p = familyEnergy f p + familyEnergy g p := by
  unfold familyEnergy depthEnergy
  ring

private lemma familyEnergy_smul (c : ℝ) (f : ℝ → ℝ) (p : DepthPair) :
    familyEnergy (fun t => c * f t) p = c * familyEnergy f p := by
  unfold familyEnergy depthEnergy
  ring

private lemma familyEnergy_sum {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (p : DepthPair) :
    familyEnergy (fun t => ∑ i, f i t) p = ∑ i, familyEnergy (f i) p := by
  unfold familyEnergy depthEnergy
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

private lemma energyAt_sum (s : Scales n) (c : Weights n) (p : DepthPair) :
    energyAt s c p =
      familyEnergy (fun t => Real.exp (bigExponent s * t)) p +
      (∑ i, familyEnergy (fun t => Real.exp (low s i * t)) p) +
      ∑ i, coefficient c i * familyEnergy (fun t => Real.exp (high s i * t)) p := by
  change familyEnergy (mixture s c) p = _
  unfold mixture
  rw [familyEnergy_add, familyEnergy_add, familyEnergy_sum, familyEnergy_sum]
  simp only [familyEnergy_smul]

/-! ## Separated scales and exponentially suppressed terms -/

private lemma factor_power_strict {R a b : ℝ} {i j : ℕ}
    (hR : 2 < R) (ha : a ≤ 2) (hb : 1 / 2 ≤ b) (hij : i + 3 ≤ j) :
    a * R ^ i < b * R ^ j := by
  have hpos : 0 < R ^ i := pow_pos (by linarith) _
  have hpow : R ^ i * R ^ 3 ≤ R ^ j := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith) hij
  have hcube : 4 < R ^ 3 := by
    have := pow_lt_pow_left₀ hR (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : 3 ≠ 0)
    norm_num at this
    linarith
  calc
    a * R ^ i ≤ 2 * R ^ i := mul_le_mul_of_nonneg_right ha hpos.le
    _ < (1 / 2) * R ^ j := by nlinarith [mul_pos hpos (sub_pos.mpr hcube)]
    _ ≤ b * R ^ j := mul_le_mul_of_nonneg_right hb (by positivity)

private lemma low_pos (s : Scales n) (i : Index n) : 0 < low s i := by
  unfold low baseLow
  exact mul_pos (lt_of_lt_of_le (by norm_num) (s.alpha_mem i).1) (pow_pos (base_pos s) _)

private lemma high_pos (s : Scales n) (i : Index n) : 0 < high s i := by
  unfold high baseHigh
  exact mul_pos (lt_of_lt_of_le (by norm_num) (s.beta_mem i).1) (pow_pos (base_pos s) _)

private lemma low_strictMono (s : Scales n) : StrictMono (low s) := by
  intro i j hij
  exact factor_power_strict (two_lt_base s) (s.alpha_mem i).2 (s.alpha_mem j).1
    (by change i.val < j.val at hij; omega)

private lemma high_strictAnti (s : Scales n) : StrictAnti (high s) := by
  intro i j hij
  exact factor_power_strict (two_lt_base s) (s.beta_mem j).2 (s.beta_mem i).1
    (by have hi := i.isLt; have hj := j.isLt; change i.val < j.val at hij; omega)

private lemma low_lt_high (s : Scales n) (i j : Index n) : low s i < high s j := by
  exact factor_power_strict (two_lt_base s) (s.alpha_mem i).2 (s.beta_mem j).1
    (by have hi := i.isLt; have hj := j.isLt; omega)

private lemma high_lt_bigExponent (s : Scales n) (i : Index n) : high s i < bigExponent s := by
  change s.beta i * base s ^ _ < base s ^ _
  simpa only [one_mul] using factor_power_strict (R := base s) (a := s.beta i) (b := 1)
    (two_lt_base s) (s.beta_mem i).2 (by norm_num) (by have hi := i.isLt; omega)

private lemma low_lt_bigExponent (s : Scales n) (i : Index n) : low s i < bigExponent s :=
  (low_lt_high s i i).trans (high_lt_bigExponent s i)

private lemma low_hasExponent (s : Scales n) (i : Index n) : HasExponent s (low s i) :=
  Or.inr (Or.inl ⟨i, rfl⟩)

private lemma high_hasExponent (s : Scales n) (i : Index n) : HasExponent s (high s i) :=
  Or.inr (Or.inr ⟨i, rfl⟩)

private lemma big_hasExponent (s : Scales n) : HasExponent s (bigExponent s) := Or.inl rfl

private lemma hasExponent_pos (s : Scales n) {l : ℝ} (hl : HasExponent s l) : 0 < l := by
  rcases hl with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact pow_pos (base_pos s) _
  · exact low_pos s i
  · exact high_pos s i

private lemma hasExponent_le_big (s : Scales n) {l : ℝ} (hl : HasExponent s l) :
    l ≤ bigExponent s := by
  rcases hl with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact le_rfl
  · exact (low_lt_bigExponent s i).le
  · exact (high_lt_bigExponent s i).le

private lemma exponential_suppression (s : Scales n) (c : Weights n)
    (hs : ScaleEstimates s c) {l m : ℝ} (hl : HasExponent s l)
    (hm : HasExponent s m) (hml : m < l) :
    Real.exp (-(l * (s.r / m))) ≤ 1 / base s ^ 2 := by
  rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hratio, _, hsupp, _⟩
  have ht : base s ^ 3 / 4 ≤ l / m := hratio l m hl hm hml
  have he := hsupp (l / m) s.r ht (by linarith [s.rLarge])
  convert he.1 using 1
  congr 1
  ring

private lemma exp_neg_match (s : Scales n) {l : ℝ} (hl : 0 < l) :
    Real.exp (-(l * (s.r / l))) = 1 / base s := by
  have he : l * (s.r / l) = s.r := by field_simp
  rw [he, Real.exp_neg]
  simp [base]

/-! ## Trial points and the regional upper bound -/

private def trial (s : Scales n) (i : Index n) : DepthPair :=
  (s.r / high s i, s.r / low s i)

private lemma trial_mem_region (s : Scales n) (i : Index n) : trial s i ∈ region s i := by
  have hr : 0 ≤ s.r := by linarith [s.rLarge]
  have hR := two_lt_base s
  have hRpos := base_pos s
  have hRr : s.r + 1 ≤ base s := Real.add_one_le_exp s.r
  have hsmall : 2 * s.r ≤ base s ^ 2 := by
    have hsquare := mul_self_le_mul_self (by linarith : 0 ≤ s.r + 1) hRr
    nlinarith [sq_nonneg s.r]
  have hlow : 1 / base s ^ (4 * (i.val + 1) + 1) ≤ s.r / low s i := by
    rw [div_le_div_iff₀ (pow_pos hRpos _) (low_pos s i)]
    unfold low baseLow
    rw [pow_add, pow_one]
    have hh : s.alpha i ≤ s.r * base s := by
      have := mul_le_mul_of_nonneg_left (by linarith : 2 ≤ base s) hr
      linarith [(s.alpha_mem i).2, s.rLarge]
    nlinarith [mul_le_mul_of_nonneg_right hh (pow_pos hRpos (4 * (i.val + 1))).le]
  have hupp : s.r / low s i ≤ 1 / base s ^ (4 * (i.val + 1) - 2) := by
    rw [div_le_div_iff₀ (low_pos s i) (pow_pos hRpos _)]
    have hexp : 4 * (i.val + 1) = (4 * (i.val + 1) - 2) + 2 := by omega
    unfold low baseLow
    have hpow : base s ^ (4 * (i.val + 1)) =
        base s ^ (4 * (i.val + 1) - 2) * base s ^ 2 := by
      calc
        _ = base s ^ ((4 * (i.val + 1) - 2) + 2) := congrArg (fun j : ℕ => base s ^ j) hexp
        _ = _ := pow_add _ _ _
    rw [hpow]
    have hh : s.r ≤ s.alpha i * base s ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right (s.alpha_mem i).1 (pow_nonneg hRpos.le 2)]
    nlinarith [mul_le_mul_of_nonneg_right hh (pow_pos hRpos (4 * (i.val + 1) - 2)).le]
  refine ⟨?_, hlow, hupp⟩
  refine ⟨div_nonneg hr (high_pos s i).le, ?_, ?_⟩
  · exact div_le_div_of_nonneg_left hr (low_pos s i) (low_lt_high s i i).le
  · exact hupp.trans (region_upper_lt_half s i).le

private lemma trial_product (s : Scales n) (c : Weights n) (hs : ScaleEstimates s c)
    (i : Index n) :
    bigExponent s * ((trial s i).1 * (trial s i).2) ≤ 4 * s.r ^ 2 / base s := by
  rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, hprod, _⟩
  have hfactor : 1 / 4 ≤ s.alpha i * s.beta i := by
    have ha := (s.alpha_mem i).1
    have hb := (s.beta_mem i).1
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hM : 0 < bigExponent s := pow_pos (base_pos s) _
  have hfactorpos : 0 < s.alpha i * s.beta i := by linarith
  have he : bigExponent s * ((trial s i).1 * (trial s i).2) =
      s.r ^ 2 / ((s.alpha i * s.beta i) * base s) := by
    unfold trial
    dsimp only
    rw [div_mul_div_comm, mul_comm (high s i), hprod]
    field_simp
  rw [he]
  apply (div_le_div_iff₀ (mul_pos hfactorpos (base_pos s)) (base_pos s)).mpr
  nlinarith [mul_nonneg (sq_nonneg s.r) (mul_nonneg (base_pos s).le (sub_nonneg.mpr hfactor))]

private lemma trial_product_small (s : Scales n) (c : Weights n) (hs : ScaleEstimates s c)
    (_i : Index n) : 4 * s.r ^ 2 / base s ≤ 1 := by
  have hr := s.rLarge
  have hrpos : 0 < s.r := by linarith
  have hrpow : s.r ^ 16 < base s := hs.1
  have hp : s.r ^ 2 ≤ s.r ^ 14 := pow_le_pow_right₀ (by linarith) (by omega)
  have he : s.r ^ 16 = s.r ^ 14 * s.r ^ 2 := by rw [← pow_add]
  apply (div_le_iff₀ (base_pos s)).mpr
  nlinarith [sq_nonneg s.r, mul_nonneg (sub_nonneg.mpr (show 4 ≤ s.r ^ 14 by
    calc 4 ≤ s.r := by linarith
         _ ≤ s.r ^ 14 := le_self_pow₀ (by linarith) (by omega))) (sq_nonneg s.r)]

private lemma exp_trial_cross (s : Scales n) (c : Weights n) (hs : ScaleEstimates s c)
    (i : Index n) {l : ℝ} (hl : HasExponent s l) :
    Real.exp (l * ((trial s i).1 * (trial s i).2)) ≤ 1 + 8 * s.r ^ 2 / base s := by
  have hp : 0 ≤ (trial s i).1 * (trial s i).2 :=
    mul_nonneg (trial_mem_region s i).1.1 ((trial_mem_region s i).1.1.trans (trial_mem_region s i).1.2.1)
  have hnonneg := mul_nonneg (hasExponent_pos s hl).le hp
  have hu : l * ((trial s i).1 * (trial s i).2) ≤ 4 * s.r ^ 2 / base s :=
    (mul_le_mul_of_nonneg_right (hasExponent_le_big s hl) hp).trans (trial_product s c hs i)
  have habs : |l * ((trial s i).1 * (trial s i).2)| ≤ 1 := by
    rw [abs_of_nonneg hnonneg]
    exact hu.trans (trial_product_small s c hs i)
  have hh := (abs_le.mp (Real.abs_exp_sub_one_le habs)).2
  rw [abs_of_nonneg hnonneg] at hh
  calc
    _ ≤ 1 + 2 * (l * ((trial s i).1 * (trial s i).2)) := by linarith
    _ ≤ 1 + 2 * (4 * s.r ^ 2 / base s) := by gcongr
    _ = _ := by ring

private lemma exp_trial_internal (s : Scales n) (c : Weights n) (hs : ScaleEstimates s c)
    (i : Index n) {l : ℝ} (hl : HasExponent s l) :
    Real.exp (l * (2 * (trial s i).1 ^ 2 - 1)) ≤ 1 / base s ^ 2 ∧
    Real.exp (l * (2 * (trial s i).2 ^ 2 - 1)) ≤ 1 / base s ^ 2 := by
  have hp := (trial_mem_region s i).1
  have hr (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
      Real.exp (l * (2 * a ^ 2 - 1)) ≤ 1 / base s ^ 2 := by
    have hsquare : a ^ 2 ≤ 1 / 4 := by nlinarith [mul_nonneg (show 0 ≤ 1 / 2 - a by linarith) (show 0 ≤ 1 / 2 + a by linarith)]
    apply (Real.exp_le_exp.mpr (show l * (2 * a ^ 2 - 1) ≤ -l / 2 by
      nlinarith [mul_nonneg (hasExponent_pos s hl).le (show 0 ≤ 1 / 4 - a ^ 2 by linarith)])).trans
    exact (hs.2.2.2.2.2.2.2.2.2.2.2.1 l hl).2.2.2.1
  exact ⟨hr _ hp.1 (hp.2.1.trans hp.2.2), hr _ (hp.1.trans hp.2.1) hp.2.2⟩

private lemma exp_neg_nonneg_arg_le_one {l a : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) :
    Real.exp (-(l * a)) ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hl ha))

private lemma trial_low_north (s : Scales n) (c : Weights n) (hs : ScaleEstimates s c)
    (i j : Index n) :
    Real.exp (-(low s j * (trial s i).1)) ≤ 1 ∧
    Real.exp (-(low s j * (trial s i).2)) ≤
      (if j < i then 1 else 0) + (if j = i then 1 / base s else 0) + 1 / base s ^ 2 := by
  refine ⟨exp_neg_nonneg_arg_le_one (low_pos s j).le (trial_mem_region s i).1.1, ?_⟩
  have he : 0 ≤ 1 / base s ^ 2 := by positivity
  rcases lt_trichotomy j i with h | h | h
  · have hh := exp_neg_nonneg_arg_le_one (low_pos s j).le
      ((trial_mem_region s i).1.1.trans (trial_mem_region s i).1.2.1)
    simp only [h, ite_true, ne_of_lt h, ite_false]
    linarith
  · subst j
    simp only [lt_self_iff_false, ↓reduceIte, zero_add]
    have hh := exp_neg_match s (low_pos s i)
    change Real.exp (-(low s i * (s.r / low s i))) ≤ _
    rw [hh]
    linarith
  · have hh := exponential_suppression s c hs (low_hasExponent s j) (low_hasExponent s i)
      (low_strictMono s h)
    simpa only [trial, lt_asymm h, ite_false, ne_of_gt h, zero_add] using hh

private lemma trial_high_north (s : Scales n) (c : Weights n) (hs : ScaleEstimates s c)
    (i j : Index n) :
    Real.exp (-(high s j * (trial s i).1)) ≤
      (if i < j then 1 else 0) + (if j = i then 1 / base s else 0) + 1 / base s ^ 2 ∧
    Real.exp (-(high s j * (trial s i).2)) ≤ 1 / base s ^ 2 := by
  refine ⟨?_, exponential_suppression s c hs (high_hasExponent s j) (low_hasExponent s i) (low_lt_high s i j)⟩
  have he : 0 ≤ 1 / base s ^ 2 := by positivity
  rcases lt_trichotomy i j with h | h | h
  · have hh := exp_neg_nonneg_arg_le_one (high_pos s j).le (trial_mem_region s i).1.1
    simp only [h, ite_true, ne_of_gt h, ite_false]
    linarith
  · subst j
    simp only [lt_self_iff_false, ↓reduceIte, zero_add]
    have hh := exp_neg_match s (high_pos s i)
    change Real.exp (-(high s i * (s.r / high s i))) ≤ _
    rw [hh]
    linarith
  · have hh := exponential_suppression s c hs (high_hasExponent s j) (high_hasExponent s i)
      (high_strictAnti s h)
    simpa only [trial, lt_asymm h, ite_false, ne_of_lt h, zero_add] using hh

private lemma trial_big_north (s : Scales n) (c : Weights n) (hs : ScaleEstimates s c)
    (i : Index n) :
    Real.exp (-(bigExponent s * (trial s i).1)) ≤ 1 / base s ^ 2 ∧
    Real.exp (-(bigExponent s * (trial s i).2)) ≤ 1 / base s ^ 2 := by
  exact ⟨exponential_suppression s c hs (big_hasExponent s) (high_hasExponent s i) (high_lt_bigExponent s i),
    exponential_suppression s c hs (big_hasExponent s) (low_hasExponent s i) (low_lt_bigExponent s i)⟩

private def trialError (s : Scales n) : ℝ := 32 * s.r ^ 2 / base s + 6 / base s ^ 2

private lemma trial_low_energy (s : Scales n) (c : Weights n) (hs : ScaleEstimates s c)
    (i j : Index n) :
    familyEnergy (fun t => Real.exp (low s j * t)) (trial s i) ≤
      6 + 2 * (if j < i then 1 else 0) + 2 * (if j = i then 1 / base s else 0) + trialError s := by
  have hn := trial_low_north s c hs i j
  have he : 0 ≤ 2 / base s ^ 2 := by positivity
  have hx := exp_trial_cross s c hs i (low_hasExponent s j)
  have hi := exp_trial_internal s c hs i (low_hasExponent s j)
  unfold familyEnergy depthEnergy trialError
  simp only [mul_neg]
  linear_combination 2 * hn.1 + 2 * hn.2 + 4 * hx + hi.1 + hi.2 + he

private lemma trial_high_energy (s : Scales n) (c : Weights n) (hs : ScaleEstimates s c)
    (i j : Index n) :
    familyEnergy (fun t => Real.exp (high s j * t)) (trial s i) ≤
      4 + 2 * (if i < j then 1 else 0) + 2 * (if j = i then 1 / base s else 0) + trialError s := by
  have hn := trial_high_north s c hs i j
  have hx := exp_trial_cross s c hs i (high_hasExponent s j)
  have hi := exp_trial_internal s c hs i (high_hasExponent s j)
  unfold familyEnergy depthEnergy trialError
  simp only [mul_neg]
  linear_combination 2 * hn.1 + 2 * hn.2 + 4 * hx + hi.1 + hi.2

private lemma trial_big_energy (s : Scales n) (c : Weights n) (hs : ScaleEstimates s c)
    (i : Index n) :
    familyEnergy (fun t => Real.exp (bigExponent s * t)) (trial s i) ≤ 4 + trialError s := by
  have hn := trial_big_north s c hs i
  have hx := exp_trial_cross s c hs i (big_hasExponent s)
  have hi := exp_trial_internal s c hs i (big_hasExponent s)
  unfold familyEnergy depthEnergy trialError
  simp only [mul_neg]
  linear_combination 2 * hn.1 + 2 * hn.2 + 4 * hx + hi.1 + hi.2

private lemma sum_low_count (i : Index n) :
    (∑ j : Index n, if j < i then (1 : ℝ) else 0) = i.val := by
  have hh : (Finset.univ.filter (fun j : Index n => j < i)) = Finset.Iio i := by
    ext j
    simp
  rw [← Finset.sum_filter, hh]
  simp [Fin.card_Iio]

private lemma trial_energy_bound (s : Scales n) (c : Weights n)
    (hc : c ∈ weightBox n) (hs : ScaleEstimates s c) (i : Index n) :
    energyAt s c (trial s i) ≤ level s c i +
      totalWeight c * trialError s + 2 * (coefficient c i + 1) / base s := by
  rw [energyAt_sum]
  calc
    _ ≤ (4 + trialError s) +
        (∑ j : Index n, (6 + 2 * (if j < i then 1 else 0) +
          2 * (if j = i then 1 / base s else 0) + trialError s)) +
        (∑ j : Index n, coefficient c j * (4 + 2 * (if i < j then 1 else 0) +
          2 * (if j = i then 1 / base s else 0) + trialError s)) := by
      apply add_le_add
      · exact add_le_add (trial_big_energy s c hs i) (Finset.sum_le_sum fun j _ => trial_low_energy s c hs i j)
      · apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (trial_high_energy s c hs i j) (coefficient_pos c hc j).le
    _ = _ := by
      have hlo : (∑ j : Index n, (6 + 2 * (if j < i then 1 else 0) +
          2 * (if j = i then 1 / base s else 0) + trialError s)) =
          (n + 1 : ℕ) * 6 + 2 * (i.val : ℝ) + 2 / base s + (n + 1 : ℕ) * trialError s := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_low_count,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hhi : (∑ j : Index n, coefficient c j * (4 + 2 * (if i < j then 1 else 0) +
          2 * (if j = i then 1 / base s else 0) + trialError s)) =
          4 * (∑ j : Index n, coefficient c j) +
            2 * (∑ j : Index n, if i < j then coefficient c j else 0) +
            2 * coefficient c i / base s + trialError s * (∑ j : Index n, coefficient c j) := by
        calc
          _ = ∑ j : Index n, (4 * coefficient c j +
              2 * (if i < j then coefficient c j else 0) +
              2 * (if j = i then coefficient c j / base s else 0) + trialError s * coefficient c j) := by
            apply Finset.sum_congr rfl
            intro j _
            split_ifs <;> ring
          _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
      rw [hlo, hhi]
      unfold level totalWeight
      ring

private lemma trial_error_bound (s : Scales n) (c : Weights n)
    (hc : c ∈ weightBox n) (hs : ScaleEstimates s c) (i : Index n) :
    totalWeight c * trialError s + 2 * (coefficient c i + 1) / base s ≤ upperError s := by
  have hr : 0 ≤ s.r := by linarith [s.rLarge]
  have hR := (one_lt_base s).le
  have hRpos := base_pos s
  have hpow : base s ≤ base s ^ 2 := le_self_pow₀ hR (by norm_num)
  have hfrac : 6 / base s ^ 2 ≤ 6 / base s :=
    div_le_div_of_nonneg_left (by norm_num) hRpos hpow
  have herr : trialError s ≤ (32 * s.r ^ 2 + 6) / base s := by
    unfold trialError
    rw [add_div]
    exact add_le_add_right hfrac _
  have herrpos : 0 ≤ trialError s := by unfold trialError; positivity
  have hW : totalWeight c ≤ s.r := hs.2.2.2.1
  have hcoef : 2 * (coefficient c i + 1) ≤ 5 := by
    linarith [(coefficient_bounds c hc i).2]
  have hr3 : 1 ≤ s.r ^ 3 := one_le_pow₀ (by linarith [s.rLarge])
  have hrr3 : s.r ≤ s.r ^ 3 := le_self_pow₀ (by linarith [s.rLarge]) (by norm_num)
  have hpoly : 32 * s.r ^ 3 + 6 * s.r + 5 ≤ s.r ^ 4 := by
    have hh := mul_le_mul_of_nonneg_right (show 43 ≤ s.r by linarith [s.rLarge]) (pow_nonneg hr 3)
    nlinarith
  calc
    _ ≤ s.r * ((32 * s.r ^ 2 + 6) / base s) + 5 / base s := by
      exact add_le_add ((mul_le_mul_of_nonneg_right hW herrpos).trans
        (mul_le_mul_of_nonneg_left herr hr))
        (div_le_div_of_nonneg_right hcoef hRpos.le)
    _ = (32 * s.r ^ 3 + 6 * s.r + 5) / base s := by ring
    _ ≤ upperError s := div_le_div_of_nonneg_right hpoly hRpos.le

private lemma level_upper (s : Scales n) (c : Weights n) (hc : c ∈ weightBox n)
    (i : Index n) : level s c i ≤ 8 * totalWeight c := by
  have hsum : 0 ≤ ∑ j : Index n, coefficient c j :=
    Finset.sum_nonneg fun j _ => (coefficient_pos c hc j).le
  have hfuture : (∑ j : Index n, if i < j then coefficient c j else 0) ≤
      ∑ j : Index n, coefficient c j := by
    apply Finset.sum_le_sum
    intro j _
    split_ifs
    · exact le_rfl
    · exact (coefficient_pos c hc j).le
  have hi : (i.val : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast i.isLt.le
  unfold level totalWeight
  push_cast at *
  linarith

private lemma level_upper_strict (s : Scales n) (c : Weights n)
    (hc : c ∈ weightBox n) (hs : ScaleEstimates s c) (i : Index n) :
    level s c i + upperError s < 10 * totalWeight c := by
  have hD : upperError s < 1 / 100 := hs.2.2.2.2.2.2.1
  have hW : 1 ≤ totalWeight c := hs.2.2.1
  linarith [level_upper s c hc i]

private lemma regional_minimum_upper (s : Scales n) (c : Weights n)
    (hc : c ∈ weightBox n) (hs : ScaleEstimates s c) (i : Index n) (p : DepthPair)
    (hp : MinimizesOn (energyAt s c) (region s i) p) :
    energyAt s c p ≤ level s c i + upperError s ∧
      level s c i + upperError s < 10 * totalWeight c := by
  refine ⟨?_, level_upper_strict s c hc hs i⟩
  calc
    _ ≤ energyAt s c (trial s i) := hp.2 _ (trial_mem_region s i)
    _ ≤ level s c i + totalWeight c * trialError s + 2 * (coefficient c i + 1) / base s :=
      trial_energy_bound s c hc hs i
    _ ≤ level s c i + upperError s := by linarith [trial_error_bound s c hc hs i]

/-! ## Small pole arguments and the regional matching-term lower bound -/

private lemma power_ratio_le (s : Scales n) (a b d : ℕ) (hab : a + d ≤ b) :
    base s ^ a / base s ^ b ≤ 1 / base s ^ d := by
  calc
    _ ≤ base s ^ a / base s ^ (a + d) := by
      apply div_le_div_of_nonneg_left (pow_nonneg (base_pos s).le _) (pow_pos (base_pos s) _)
      exact pow_le_pow_right₀ (one_lt_base s).le hab
    _ = _ := by rw [pow_add]; field_simp [ne_of_gt (base_pos s)]

private lemma low_le_top (s : Scales n) (j : Index n) :
    low s j ≤ 2 * base s ^ (4 * (n + 1)) := by
  have hRpos := base_pos s
  unfold low baseLow
  apply mul_le_mul (s.alpha_mem j).2
  · exact pow_le_pow_right₀ (one_lt_base s).le (by have hj := j.isLt; omega)
  · positivity
  · norm_num

private lemma low_shallow_small (s : Scales n) (c : Weights n) (hs : ScaleEstimates s c)
    (p : DepthPair) (hp : p ∈ depthSet) (henergy : energyAt s c p ≤ 10 * totalWeight c)
    (j : Index n) : low s j * p.1 ≤ 2 * s.r / base s ^ 2 := by
  have hRpos := base_pos s
  rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsmall⟩
  have ha := (hsmall p hp henergy).2
  have hsqrt : Real.sqrt s.r ≤ s.r := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith [s.rLarge]))
  calc
    _ ≤ (2 * base s ^ (4 * (n + 1))) *
        (Real.sqrt s.r / base s ^ (4 * (n + 1) + 2)) := by
      exact mul_le_mul (low_le_top s j) ha hp.1 (by positivity)
    _ = 2 * Real.sqrt s.r / base s ^ 2 := by
      rw [pow_add]
      field_simp [ne_of_gt hRpos]
    _ ≤ _ := by gcongr

private lemma low_deep_small (s : Scales n) (p : DepthPair) (hp : p ∈ depthSet)
    (B d : ℕ) (hb : p.2 ≤ 1 / base s ^ B) (j : Index n)
    (hexp : 4 * (j.val + 1) + d ≤ B) :
    low s j * p.2 ≤ 2 / base s ^ d := by
  have hRpos := base_pos s
  have hcoef : low s j ≤ 2 * base s ^ (4 * (j.val + 1)) := by
    unfold low baseLow
    exact mul_le_mul_of_nonneg_right (s.alpha_mem j).2 (pow_nonneg hRpos.le _)
  calc
    _ ≤ (2 * base s ^ (4 * (j.val + 1))) * (1 / base s ^ B) := by
      exact mul_le_mul hcoef hb
        (hp.1.trans hp.2.1) (by positivity)
    _ = 2 * (base s ^ (4 * (j.val + 1)) / base s ^ B) := by ring
    _ ≤ 2 * (1 / base s ^ d) := mul_le_mul_of_nonneg_left (power_ratio_le s _ _ _ hexp) (by norm_num)
    _ = _ := by ring

private lemma shallow_from_b_lower (s : Scales n) (c : Weights n) (hs : ScaleEstimates s c)
    (p : DepthPair) (hp : p ∈ depthSet) (henergy : energyAt s c p ≤ 10 * totalWeight c)
    (B : ℕ) (hb : 1 / base s ^ B ≤ p.2) :
    p.1 ≤ s.r * base s ^ B / bigExponent s := by
  rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsmall⟩
  have hprod := (hsmall p hp henergy).1
  have hM : 0 < bigExponent s := pow_pos (base_pos s) _
  have hbound : bigExponent s * p.1 / base s ^ B ≤ s.r := by
    calc
      _ = (bigExponent s * p.1) * (1 / base s ^ B) := by ring
      _ ≤ (bigExponent s * p.1) * p.2 :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg hM.le hp.1)
      _ = bigExponent s * (p.1 * p.2) := by ring
      _ ≤ _ := hprod
  apply (le_div_iff₀ hM).mpr
  have hh := (div_le_iff₀ (pow_pos (base_pos s) B)).mp hbound
  simpa only [mul_comm] using hh

private lemma high_shallow_small (s : Scales n) (c : Weights n) (hs : ScaleEstimates s c)
    (p : DepthPair) (hp : p ∈ depthSet) (henergy : energyAt s c p ≤ 10 * totalWeight c)
    (B d : ℕ) (hb : 1 / base s ^ B ≤ p.2) (j : Index n)
    (hexp : (8 * (n + 1) + 4 - 4 * (j.val + 1) + 1) + B + d ≤ 8 * (n + 1) + 4) :
    high s j * p.1 ≤ 2 * s.r / base s ^ d := by
  have hRpos := base_pos s
  have ha := shallow_from_b_lower s c hs p hp henergy B hb
  have hr : 0 ≤ s.r := by linarith [s.rLarge]
  have hcoef : high s j ≤ 2 * base s ^ (8 * (n + 1) + 4 - 4 * (j.val + 1) + 1) := by
    unfold high baseHigh
    exact mul_le_mul_of_nonneg_right (s.beta_mem j).2 (pow_nonneg hRpos.le _)
  calc
    _ ≤ (2 * base s ^ (8 * (n + 1) + 4 - 4 * (j.val + 1) + 1)) *
        (s.r * base s ^ B / bigExponent s) := by
      exact mul_le_mul hcoef ha hp.1 (by positivity)
    _ = (2 * s.r) * (base s ^ ((8 * (n + 1) + 4 - 4 * (j.val + 1) + 1) + B) /
        base s ^ (8 * (n + 1) + 4)) := by
      unfold bigExponent
      rw [pow_add]
      ring
    _ ≤ (2 * s.r) * (1 / base s ^ d) :=
      mul_le_mul_of_nonneg_left (power_ratio_le s _ _ _ hexp) (by positivity)
    _ = _ := by ring

private lemma regional_low_deep_small (s : Scales n) (p : DepthPair) (i j : Index n)
    (hp : p ∈ region s i) (hji : j < i) : low s j * p.2 ≤ 2 * s.r / base s ^ 2 := by
  have hh := low_deep_small s p hp.1 (4 * (i.val + 1) - 2) 2 hp.2.2 j
    (by change j.val < i.val at hji; omega)
  have hr : 1 ≤ s.r := by linarith [s.rLarge]
  exact hh.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

private lemma regional_high_shallow_small (s : Scales n) (c : Weights n)
    (hs : ScaleEstimates s c) (p : DepthPair) (i j : Index n) (hp : p ∈ region s i)
    (henergy : energyAt s c p ≤ 10 * totalWeight c) (hij : i < j) :
    high s j * p.1 ≤ 2 * s.r / base s ^ 2 := by
  apply high_shallow_small s c hs p hp.1 henergy (4 * (i.val + 1) + 1) 2 hp.2.1 j
  have hj := j.isLt
  have hi := i.isLt
  change i.val < j.val at hij
  omega

private lemma exp_neg_lower {x U : ℝ} (hx : x ≤ U) :
    1 - U ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

private lemma kernel_lower (l : ℝ) (hl : 0 ≤ l) (p : DepthPair) (hp : p ∈ depthSet) :
    4 + 2 * Real.exp (-(l * p.1)) + 2 * Real.exp (-(l * p.2)) ≤
      familyEnergy (fun t => Real.exp (l * t)) p := by
  have hx : 1 ≤ Real.exp (l * (p.1 * p.2)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hl (mul_nonneg hp.1 (hp.1.trans hp.2.1)))
  have hiA := (Real.exp_pos (l * (2 * p.1 ^ 2 - 1))).le
  have hiB := (Real.exp_pos (l * (2 * p.2 ^ 2 - 1))).le
  unfold familyEnergy depthEnergy
  simp only [mul_neg]
  linarith

private lemma kernel_cross_lower (l : ℝ) (p : DepthPair) :
    4 * Real.exp (l * (p.1 * p.2)) ≤ familyEnergy (fun t => Real.exp (l * t)) p := by
  have hA := (Real.exp_pos (l * -p.1)).le
  have hB := (Real.exp_pos (l * -p.2)).le
  have hiA := (Real.exp_pos (l * (2 * p.1 ^ 2 - 1))).le
  have hiB := (Real.exp_pos (l * (2 * p.2 ^ 2 - 1))).le
  unfold familyEnergy depthEnergy
  linarith

private lemma regional_low_energy_lower (s : Scales n) (c : Weights n)
    (hs : ScaleEstimates s c) (p : DepthPair) (i j : Index n) (hp : p ∈ region s i)
    (henergy : energyAt s c p ≤ 10 * totalWeight c) :
    6 + 2 * (if j < i then 1 else 0) +
      2 * (if j = i then Real.exp (-(low s j * p.2)) else 0) - 4 * (2 * s.r / base s ^ 2) ≤
      familyEnergy (fun t => Real.exp (low s j * t)) p := by
  have hA := exp_neg_lower (low_shallow_small s c hs p hp.1 henergy j)
  have hB := (Real.exp_pos (-(low s j * p.2))).le
  have hk := kernel_lower (low s j) (low_pos s j).le p hp.1
  have hU : 0 ≤ 2 * s.r / base s ^ 2 := by have := base_pos s; have := s.rLarge; positivity
  by_cases hji : j < i
  · have hB' := exp_neg_lower (regional_low_deep_small s p i j hp hji)
    simp only [hji, ite_true, ne_of_lt hji, ite_false]
    linarith
  · by_cases hji' : j = i
    · subst j
      simp only [lt_self_iff_false, ite_false, ite_true]
      linarith
    · simp only [hji, ite_false, hji']
      linarith

private lemma regional_high_energy_lower (s : Scales n) (c : Weights n)
    (hs : ScaleEstimates s c) (p : DepthPair) (i j : Index n) (hp : p ∈ region s i)
    (henergy : energyAt s c p ≤ 10 * totalWeight c) :
    4 + 2 * (if i < j then 1 else 0) +
      2 * (if j = i then Real.exp (-(high s j * p.1)) else 0) - 4 * (2 * s.r / base s ^ 2) ≤
      familyEnergy (fun t => Real.exp (high s j * t)) p := by
  have hA := (Real.exp_pos (-(high s j * p.1))).le
  have hB := (Real.exp_pos (-(high s j * p.2))).le
  have hk := kernel_lower (high s j) (high_pos s j).le p hp.1
  have hU : 0 ≤ 2 * s.r / base s ^ 2 := by have := base_pos s; have := s.rLarge; positivity
  by_cases hij : i < j
  · have hA' := exp_neg_lower (regional_high_shallow_small s c hs p i j hp henergy hij)
    simp only [hij, ite_true, ne_of_gt hij, ite_false]
    linarith
  · by_cases hji : j = i
    · subst j
      simp only [lt_self_iff_false, ite_false, ite_true]
      linarith
    · simp only [hij, ite_false, hji]
      linarith

private lemma regional_loss_bound (s : Scales n) (c : Weights n) (hs : ScaleEstimates s c) :
    4 * totalWeight c * (2 * s.r / base s ^ 2) ≤ lowerError s := by
  have hr : 0 ≤ s.r := by linarith [s.rLarge]
  have hRpos := base_pos s
  have hpoly : 8 * s.r ^ 2 ≤ s.r ^ 3 := by
    have hh := mul_le_mul_of_nonneg_right (show 8 ≤ s.r by linarith [s.rLarge]) (sq_nonneg s.r)
    nlinarith
  calc
    _ ≤ 4 * s.r * (2 * s.r / base s ^ 2) := by
      gcongr
      exact hs.2.2.2.1
    _ = 8 * s.r ^ 2 / base s ^ 2 := by ring
    _ ≤ lowerError s := div_le_div_of_nonneg_right hpoly (by positivity)

private lemma regional_lower (s : Scales n) (c : Weights n)
    (hc : c ∈ weightBox n) (hs : ScaleEstimates s c) (i : Index n) (p : DepthPair)
    (hp : p ∈ region s i) (henergy : energyAt s c p ≤ 10 * totalWeight c) :
    level s c i + 2 * coefficient c i * Real.exp (-(scaled s i p).1) +
      2 * Real.exp (-(scaled s i p).2) +
      4 * (Real.exp (bigExponent s * (p.1 * p.2)) - 1) - lowerError s ≤ energyAt s c p := by
  have hlow := Finset.sum_le_sum (s := Finset.univ) (fun j _ => regional_low_energy_lower s c hs p i j hp henergy)
  have hhigh := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (regional_high_energy_lower s c hs p i j hp henergy) (coefficient_pos c hc j).le)
  have hbig := kernel_cross_lower (bigExponent s) p
  let U := 2 * s.r / base s ^ 2
  have hlo : (∑ j : Index n, (6 + 2 * (if j < i then 1 else 0) +
      2 * (if j = i then Real.exp (-(low s j * p.2)) else 0) - 4 * U)) =
      6 * (n + 1 : ℕ) + 2 * i.val + 2 * Real.exp (-(low s i * p.2)) - 4 * (n + 1 : ℕ) * U := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_low_count, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hhi : (∑ j : Index n, coefficient c j * (4 + 2 * (if i < j then 1 else 0) +
      2 * (if j = i then Real.exp (-(high s j * p.1)) else 0) - 4 * U)) =
      4 * (∑ j : Index n, coefficient c j) +
        2 * (∑ j : Index n, if i < j then coefficient c j else 0) +
        2 * coefficient c i * Real.exp (-(high s i * p.1)) - 4 * U * (∑ j : Index n, coefficient c j) := by
    calc
      _ = ∑ j : Index n, (4 * coefficient c j +
          2 * (if i < j then coefficient c j else 0) +
          2 * (if j = i then coefficient c j * Real.exp (-(high s j * p.1)) else 0) -
          4 * U * coefficient c j) := by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
  dsimp only [U] at hlo hhi
  rw [hlo] at hlow
  rw [hhi] at hhigh
  rw [energyAt_sum]
  have hsum := add_le_add (add_le_add hbig hlow) hhigh
  have hloss := regional_loss_bound s c hs
  unfold level totalWeight scaled at *
  dsimp only at *
  have hU : 0 ≤ 4 * (2 * s.r / base s ^ 2) := by
    have := base_pos s
    have := s.rLarge
    positivity
  linear_combination hsum + hloss + hU

/-! ## Uniform exclusion of the gaps between regions -/

private lemma selected_pole_lower (l a U : ℝ) (hU : 0 ≤ U) (P : Prop) [Decidable P]
    (hsmall : P → l * a ≤ U) :
    (if P then 1 else 0) - U ≤ Real.exp (-(l * a)) := by
  by_cases hP : P
  · simpa only [hP, ite_true] using exp_neg_lower (hsmall hP)
  · simp only [hP, ite_false]
    linarith [(Real.exp_pos (-(l * a))).le]

private lemma flagged_energy_lower (s : Scales n) (c : Weights n) (hc : c ∈ weightBox n)
    (p : DepthPair) (hp : p ∈ depthSet) (U : ℝ) (hU : 0 ≤ U)
    (A B : Index n → Prop) [DecidablePred A] [DecidablePred B]
    (hLA : ∀ j, low s j * p.1 ≤ U)
    (hLB : ∀ j, A j → low s j * p.2 ≤ U)
    (hHA : ∀ j, B j → high s j * p.1 ≤ U) :
    4 * totalWeight c + 2 * (n + 1 : ℕ) +
      2 * (∑ j : Index n, if A j then (1 : ℝ) else 0) +
      2 * (∑ j : Index n, if B j then coefficient c j else 0) -
      4 * totalWeight c * U ≤ energyAt s c p := by
  have low_bound (j : Index n) :
      6 + 2 * (if A j then 1 else 0) - 4 * U ≤
        familyEnergy (fun t => Real.exp (low s j * t)) p := by
    have hA := exp_neg_lower (hLA j)
    have hB := selected_pole_lower (low s j) p.2 U hU (A j) (hLB j)
    have hk := kernel_lower (low s j) (low_pos s j).le p hp
    linarith
  have high_bound (j : Index n) :
      4 + 2 * (if B j then 1 else 0) - 4 * U ≤
        familyEnergy (fun t => Real.exp (high s j * t)) p := by
    have hA := selected_pole_lower (high s j) p.1 U hU (B j) (hHA j)
    have hB := (Real.exp_pos (-(high s j * p.2))).le
    have hk := kernel_lower (high s j) (high_pos s j).le p hp
    linarith
  have hlow := Finset.sum_le_sum (s := Finset.univ) (fun j _ => low_bound j)
  have hhigh := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (high_bound j) (coefficient_pos c hc j).le)
  have hbig : 4 ≤ familyEnergy (fun t => Real.exp (bigExponent s * t)) p := by
    have hk := kernel_lower (bigExponent s) (hasExponent_pos s (big_hasExponent s)).le p hp
    have ha := (Real.exp_pos (-(bigExponent s * p.1))).le
    have hb := (Real.exp_pos (-(bigExponent s * p.2))).le
    linarith
  have hlo : (∑ j : Index n, (6 + 2 * (if A j then 1 else 0) - 4 * U)) =
      6 * (n + 1 : ℕ) + 2 * (∑ j : Index n, if A j then (1 : ℝ) else 0) - 4 * (n + 1 : ℕ) * U := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hhi : (∑ j : Index n, coefficient c j * (4 + 2 * (if B j then 1 else 0) - 4 * U)) =
      4 * (∑ j : Index n, coefficient c j) +
        2 * (∑ j : Index n, if B j then coefficient c j else 0) - 4 * U * (∑ j : Index n, coefficient c j) := by
    calc
      _ = ∑ j : Index n, (4 * coefficient c j + 2 * (if B j then coefficient c j else 0) - 4 * U * coefficient c j) := by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> ring
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlo] at hlow
  rw [hhi] at hhigh
  rw [energyAt_sum]
  have hsum := add_le_add (add_le_add hbig hlow) hhigh
  unfold totalWeight at *
  linear_combination hsum + 4 * hU

private lemma outside_loss_bound (s : Scales n) (c : Weights n) (hs : ScaleEstimates s c) :
    4 * totalWeight c * (2 * s.r / base s) ≤ slopeError s := by
  have hr : 0 ≤ s.r := by linarith [s.rLarge]
  have hRpos := base_pos s
  have hpoly : 8 * s.r ^ 2 ≤ s.r ^ 3 := by
    have hh := mul_le_mul_of_nonneg_right (show 8 ≤ s.r by linarith [s.rLarge]) (sq_nonneg s.r)
    nlinarith
  calc
    _ ≤ 4 * s.r * (2 * s.r / base s) := by
      gcongr
      exact hs.2.2.2.1
    _ = 8 * s.r ^ 2 / base s := by ring
    _ ≤ slopeError s := div_le_div_of_nonneg_right hpoly hRpos.le

private lemma outside_low_shallow_small (s : Scales n) (c : Weights n)
    (hs : ScaleEstimates s c) (p : DepthPair) (hp : p ∈ depthSet)
    (henergy : energyAt s c p ≤ 10 * totalWeight c) (j : Index n) :
    low s j * p.1 ≤ 2 * s.r / base s := by
  have hh := low_shallow_small s c hs p hp henergy j
  apply hh.trans
  apply div_le_div_of_nonneg_left
  · have := s.rLarge; positivity
  · exact base_pos s
  · exact le_self_pow₀ (one_lt_base s).le (by norm_num)

private lemma sum_low_count_le (i : Index n) :
    (∑ j : Index n, if j ≤ i then (1 : ℝ) else 0) = i.val + 1 := by
  have hh : (Finset.univ.filter (fun j : Index n => j ≤ i)) = Finset.Iic i := by
    ext j
    simp
  rw [← Finset.sum_filter, hh]
  simp [Fin.card_Iic]

private lemma sum_coefficient_from_zero (c : Weights n) :
    (∑ j : Index n, coefficient c j) =
      1 + ∑ j : Index n, if (0 : Index n) < j then coefficient c j else 0 := by
  calc
    _ = ∑ j : Index n, ((if j = 0 then 1 else 0) +
        (if (0 : Index n) < j then coefficient c j else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = 0
      · subst j
        simp [coefficient]
      · have hjpos : (0 : Index n) < j := Fin.pos_iff_ne_zero.mpr hj
        simp [hj, hjpos]
    _ = _ := by simp [Finset.sum_add_distrib]

private lemma first_gap_lower (s : Scales n) (c : Weights n)
    (hc : c ∈ weightBox n) (hs : ScaleEstimates s c) (p : DepthPair)
    (hp : p ∈ depthSet) (henergy : energyAt s c p ≤ 10 * totalWeight c)
    (hb : 1 / base s ^ 2 ≤ p.2) :
    level s c 0 + 2 - slopeError s ≤ energyAt s c p := by
  have hU : 0 ≤ 2 * s.r / base s := by have := s.rLarge; have := base_pos s; positivity
  have hh := flagged_energy_lower s c hc p hp (2 * s.r / base s) hU
    (fun _ => False) (fun _ => True)
    (outside_low_shallow_small s c hs p hp henergy)
    (fun _ h => h.elim)
    (fun j _ => by simpa only [pow_one] using
      high_shallow_small s c hs p hp henergy 2 1 hb j (by have hj := j.isLt; omega))
  simp only [ite_false, ite_true, Finset.sum_const_zero] at hh
  have hloss := outside_loss_bound s c hs
  have hsum := sum_coefficient_from_zero c
  unfold level at *
  simp only [Fin.val_zero, Nat.cast_zero, add_zero] at *
  linarith

private lemma middle_gap_lower (s : Scales n) (c : Weights n)
    (hc : c ∈ weightBox n) (hs : ScaleEstimates s c) (p : DepthPair)
    (hp : p ∈ depthSet) (henergy : energyAt s c p ≤ 10 * totalWeight c)
    (i : Fin n) (hblo : 1 / base s ^ (4 * (i.val + 1) + 2) ≤ p.2)
    (hbhi : p.2 ≤ 1 / base s ^ (4 * (i.val + 1) + 1)) :
    level s c i.castSucc + 2 - slopeError s ≤ energyAt s c p := by
  have hr : 1 ≤ s.r := by linarith [s.rLarge]
  have hU : 0 ≤ 2 * s.r / base s := by have := base_pos s; positivity
  have hLB (j : Index n) (hj : j ≤ i.castSucc) : low s j * p.2 ≤ 2 * s.r / base s := by
    have hh := low_deep_small s p hp (4 * (i.val + 1) + 1) 1 hbhi j
      (by change j.val ≤ i.val at hj; omega)
    simp only [pow_one] at hh
    exact hh.trans (div_le_div_of_nonneg_right (by linarith) (base_pos s).le)
  have hHA (j : Index n) (hj : i.castSucc < j) : high s j * p.1 ≤ 2 * s.r / base s := by
    have hh := high_shallow_small s c hs p hp henergy (4 * (i.val + 1) + 2) 1 hblo j
      (by have hj' := j.isLt; change i.val < j.val at hj; omega)
    simpa only [pow_one] using hh
  have hh := flagged_energy_lower s c hc p hp (2 * s.r / base s) hU
    (fun j => j ≤ i.castSucc) (fun j => i.castSucc < j)
    (outside_low_shallow_small s c hs p hp henergy) hLB hHA
  rw [sum_low_count_le] at hh
  have hloss := outside_loss_bound s c hs
  unfold level
  push_cast at hh ⊢
  linarith

private lemma last_gap_lower (s : Scales n) (c : Weights n)
    (hc : c ∈ weightBox n) (hs : ScaleEstimates s c) (p : DepthPair)
    (hp : p ∈ depthSet) (henergy : energyAt s c p ≤ 10 * totalWeight c)
    (hb : p.2 ≤ 1 / base s ^ (4 * (n + 1) + 1)) :
    level s c (Fin.last n) + 2 - slopeError s ≤ energyAt s c p := by
  have hr : 1 ≤ s.r := by linarith [s.rLarge]
  have hU : 0 ≤ 2 * s.r / base s := by have := base_pos s; positivity
  have hLB (j : Index n) (_ : True) : low s j * p.2 ≤ 2 * s.r / base s := by
    have hh := low_deep_small s p hp (4 * (n + 1) + 1) 1 hb j (by have hj := j.isLt; omega)
    simp only [pow_one] at hh
    exact hh.trans (div_le_div_of_nonneg_right (by linarith) (base_pos s).le)
  have hh := flagged_energy_lower s c hc p hp (2 * s.r / base s) hU
    (fun _ => True) (fun _ => False)
    (outside_low_shallow_small s c hs p hp henergy) hLB (fun _ h => h.elim)
  simp only [ite_false, ite_true, Finset.sum_const_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hh
  have hloss := outside_loss_bound s c hs
  have hfuture : (∑ j : Index n, if Fin.last n < j then coefficient c j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [not_lt_of_ge (Fin.le_last j)]
  unfold level
  rw [hfuture]
  simp only [Fin.val_last]
  push_cast at hh ⊢
  linarith

private lemma outside_gap (s : Scales n) (p : DepthPair) (hp : p ∈ depthSet)
    (hout : ∀ i, p ∉ region s i) :
    1 / base s ^ 2 < p.2 ∨
      (∃ i : Fin n, 1 / base s ^ (4 * (i.val + 1) + 2) < p.2 ∧
        p.2 < 1 / base s ^ (4 * (i.val + 1) + 1)) ∨
      p.2 < 1 / base s ^ (4 * (n + 1) + 1) := by
  classical
  let S : Finset (Index n) := Finset.univ.filter (fun i =>
    1 / base s ^ (4 * (i.val + 1) + 1) ≤ p.2)
  by_cases hS : S.Nonempty
  · let i : Index n := S.min' hS
    have hi_mem : i ∈ S := Finset.min'_mem _ _
    have hi_lower : 1 / base s ^ (4 * (i.val + 1) + 1) ≤ p.2 :=
      (Finset.mem_filter.mp hi_mem).2
    have hi_upper : 1 / base s ^ (4 * (i.val + 1) - 2) < p.2 := by
      by_contra! h
      exact hout i ⟨hp, hi_lower, h⟩
    by_cases hi0 : i.val = 0
    · left
      simpa only [hi0, Nat.zero_add, Nat.reduceMul, Nat.reduceSub] using hi_upper
    · right
      left
      let j : Fin n := ⟨i.val - 1, by have hi := i.isLt; omega⟩
      refine ⟨j, ?_, ?_⟩
      · have hexp : 4 * (j.val + 1) + 2 = 4 * (i.val + 1) - 2 := by dsimp only [j]; omega
        simpa only [hexp] using hi_upper
      · by_contra! h
        have hj_mem : j.castSucc ∈ S := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, h⟩
        have hmin := Finset.min'_le S j.castSucc hj_mem
        change i ≤ j.castSucc at hmin
        have hv : i.val ≤ j.val := hmin
        dsimp only [j] at hv
        omega
  · right
    right
    by_contra! h
    apply hS
    exact ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [Fin.val_last] using h⟩⟩

private lemma outside_lower (s : Scales n) (c : Weights n)
    (hc : c ∈ weightBox n) (hs : ScaleEstimates s c) (p : DepthPair)
    (hp : p ∈ depthSet) (hout : ∀ i, p ∉ region s i)
    (henergy : energyAt s c p ≤ 10 * totalWeight c) :
    ∃ i : Index n, level s c i + 2 - slopeError s ≤ energyAt s c p := by
  rcases outside_gap s p hp hout with hb | ⟨i, hlo, hhi⟩ | hb
  · exact ⟨0, first_gap_lower s c hc hs p hp henergy hb.le⟩
  · exact ⟨i.castSucc, middle_gap_lower s c hc hs p hp henergy i hlo.le hhi.le⟩
  · exact ⟨Fin.last n, last_gap_lower s c hc hs p hp henergy hb.le⟩

private lemma outside_strict_comparison (s : Scales n) (c : Weights n)
    (hc : c ∈ weightBox n) (hs : ScaleEstimates s c) (p : DepthPair)
    (hp : p ∈ depthSet) (hout : ∀ i, p ∉ region s i) :
    ∃ i q, q ∈ region s i ∧ energyAt s c q < energyAt s c p := by
  by_cases henergy : energyAt s c p ≤ 10 * totalWeight c
  · obtain ⟨i, hi⟩ := outside_lower s c hc hs p hp hout henergy
    obtain ⟨q, hq⟩ := region_minimizer_exists s c i
    refine ⟨i, q, hq.1, ?_⟩
    have hqupper := (regional_minimum_upper s c hc hs i q hq).1
    have hD : upperError s < 1 / 100 := hs.2.2.2.2.2.2.1
    have hδ : slopeError s < upperError s := hs.2.2.2.2.2.2.2.2.1
    linarith
  · obtain ⟨q, hq⟩ := region_minimizer_exists s c (0 : Index n)
    refine ⟨0, q, hq.1, ?_⟩
    have hqupper := regional_minimum_upper s c hc hs 0 q hq
    exact (hqupper.1.trans_lt hqupper.2).trans (lt_of_not_ge henergy)

/-- The separated regions attain their minima, satisfy the uniform two-sided
energy estimates, and strictly dominate every point outside their union. -/
theorem n07 : FivePointMonotone.PhaseDiagram.Phases.n07Spec := by
  intro n s c hc hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨compact_region s i, region_minimizer_exists s c i⟩
  · exact regions_disjoint s
  · exact regional_minimum_upper s c hc hs
  · exact regional_lower s c hc hs
  · exact outside_strict_comparison s c hc hs

end
end FivePointMonotone.Solutions.PhaseDiagram.N
