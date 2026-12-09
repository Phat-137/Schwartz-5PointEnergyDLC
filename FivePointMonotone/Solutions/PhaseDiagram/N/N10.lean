import FivePointMonotone.TaskStatements.PhaseDiagram.Phases

namespace FivePointMonotone.Solutions.PhaseDiagram.N

open FivePointMonotone.PhaseDiagram.Phases
open FivePointMonotone.Foundation

noncomputable section

variable {n : ℕ} {s : Scales n} {p : Weights n → Index n → DepthPair}

private def contribution (s : Scales n) (j : Index n) (q : DepthPair) : ℝ :=
  depthEnergy (fun t => Real.exp (high s j * t)) q.1 q.2

private def mainTerm (i j : Index n) : ℝ := 4 + if i < j then 2 else 0

/-! N20. Use r²/R as a common unit for the five contributions to the error. -/

private def errorUnit (s : Scales n) : ℝ := s.r ^ 2 / base s

private lemma base_large (s : Scales n) : 4 ≤ base s := by
  unfold base
  linarith only [s.rLarge, Real.add_one_le_exp s.r]

private lemma high_pos (s : Scales n) (i : Index n) : 0 < high s i := by
  have hb : 0 < s.beta i := by linarith only [(s.beta_mem i).1]
  unfold high baseHigh base
  positivity

private lemma low_pos (s : Scales n) (i : Index n) : 0 < low s i := by
  have ha : 0 < s.alpha i := by linarith only [(s.alpha_mem i).1]
  unfold low baseLow base
  positivity

private lemma error_bounds (s : Scales n) :
    1 / base s ^ 2 ≤ errorUnit s ∧ s.r / base s ≤ errorUnit s ∧
      312 * errorUnit s ≤ slopeError s := by
  have hr : 1 ≤ s.r := by linarith only [s.rLarge]
  have hR : 1 ≤ base s := by linarith only [base_large s]
  have hR0 : 0 < base s := Real.exp_pos _
  have hr2 : s.r ≤ s.r ^ 2 := le_self_pow₀ hr (by decide)
  unfold errorUnit slopeError
  refine ⟨?_, div_le_div_of_nonneg_right hr2 hR0.le, ?_⟩
  · exact (one_div_le_one_div_of_le hR0 (le_self_pow₀ hR (by decide))).trans
      (div_le_div_of_nonneg_right (hr.trans hr2) hR0.le)
  · rw [← mul_div_assoc, show s.r ^ 3 = s.r * s.r ^ 2 from pow_succ' _ 2]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [s.rLarge]) (sq_nonneg _)) hR0.le

/-- The exponent drops by at least four powers of R. Keeping just one power
is enough both to order the high exponents and to bound the small argument. -/
private lemma high_gap (s : Scales n) {i j : Index n} (hij : i < j) :
    high s j * base s ≤ 4 * high s i := by
  have hR : 1 ≤ base s := by linarith only [base_large s]
  have hbase : baseHigh s j * base s ≤ baseHigh s i := by
    unfold baseHigh
    rw [← pow_succ]
    apply pow_le_pow_right₀ hR
    change i.val < j.val at hij
    omega
  have hbeta : s.beta j ≤ 4 * s.beta i := by
    linarith only [(s.beta_mem j).2, (s.beta_mem i).1]
  have hbi : 0 ≤ s.beta i := by linarith only [(s.beta_mem i).1]
  unfold high
  rw [mul_assoc, ← mul_assoc 4]
  exact mul_le_mul hbeta hbase (by unfold baseHigh base; positivity) (by positivity)

private lemma located_exp {x : ℝ} (hx : |x - s.r + Real.log s.r| ≤ 4) :
    Real.exp (-x) ≤ 81 * errorUnit s := by
  have hr : 0 < s.r := by linarith only [s.rLarge]
  have he : Real.exp 1 ≤ 3 := by
    have h := (abs_le.mp (Real.abs_exp_sub_one_le (x := 1) (by norm_num))).2
    norm_num at h
    linarith
  have he4 : Real.exp 4 ≤ 81 := by
    have h := pow_le_pow_left₀ (Real.exp_pos _).le he 4
    rw [Real.exp_one_pow] at h
    norm_num at h
    exact h
  calc
    _ ≤ Real.exp (4 + Real.log s.r - s.r) :=
      Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hx).1])
    _ = Real.exp 4 * (s.r / base s) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log hr, mul_div_assoc, base]
    _ ≤ 81 * errorUnit s :=
      mul_le_mul he4 (error_bounds s).2.1 (by unfold base; positivity) (by norm_num)

private lemma shallow_error (s : Scales n) (i j : Index n) {a : ℝ} (ha : 0 ≤ a)
    (hx : |high s i * a - s.r + Real.log s.r| ≤ 4) (hx' : high s i * a ≤ 2 * s.r) :
    |2 * Real.exp (high s j * -a) - (if i < j then 2 else 0)| ≤ 162 * errorUnit s := by
  have hR : 0 < base s := Real.exp_pos _
  have hu : 0 ≤ errorUnit s := by unfold errorUnit; positivity
  rw [mul_neg]
  split
  next hij =>
    have hja : high s j * a ≤ 8 * (s.r / base s) := by
      rw [← mul_div_assoc, le_div_iff₀ hR]
      linarith only [mul_le_mul_of_nonneg_right (high_gap s hij) ha, hx']
    have hnonneg := mul_nonneg (high_pos s j).le ha
    have hexp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnonneg)
    rw [abs_le]
    constructor <;> linarith only [Real.add_one_le_exp (-(high s j * a)), hexp,
      hja, (error_bounds s).2.1, hu]
  next hij =>
    have hji : high s i ≤ high s j := by
      rcases (le_of_not_gt hij).eq_or_lt with h | h
      · exact h ▸ le_rfl
      · linarith only [high_gap s h, mul_le_mul_of_nonneg_left (base_large s) (high_pos s i).le]
    have he := (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hji ha))).trans
      (located_exp hx)
    rw [sub_zero, abs_of_nonneg (by positivity)]
    linarith only [he]

/-- The product identity for the matched exponents and the scaled location
give a direct bound on the positive argument Hⱼab. -/
private lemma cross_error (s : Scales n) (i j : Index n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : high s i * a ≤ 2 * s.r) (hy : low s i * b ≤ 2 * s.r)
    (hprod : low s i * high s i = s.alpha i * s.beta i * (bigExponent s * base s))
    (hj : high s j ≤ bigExponent s) (hsmall : slopeError s ≤ 1) :
    |Real.exp (high s j * (a * b)) - 1| ≤ 32 * errorUnit s := by
  have hR : 0 < base s := Real.exp_pos _
  have hr : 0 < s.r := by linarith only [s.rLarge]
  have hab := mul_nonneg ha hb
  have hfactor : 1 / 4 ≤ s.alpha i * s.beta i := by
    have ha' : 0 ≤ s.alpha i := by linarith only [(s.alpha_mem i).1]
    have h := mul_le_mul (s.alpha_mem i).1 (s.beta_mem i).1 (by norm_num) ha'
    linarith only [h]
  have hbound : bigExponent s * base s ≤ 4 * (low s i * high s i) := by
    rw [hprod]
    have hM : 0 ≤ bigExponent s * base s := by unfold bigExponent; positivity
    linarith only [mul_le_mul_of_nonneg_right hfactor hM]
  have hz : |high s j * (a * b)| ≤ 16 * errorUnit s := by
    rw [abs_of_nonneg (mul_nonneg (high_pos s j).le hab), errorUnit, ← mul_div_assoc,
      le_div_iff₀ hR]
    calc
      _ = high s j * base s * (a * b) := by ring
      _ ≤ 4 * (low s i * high s i) * (a * b) :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hj hR.le).trans hbound) hab
      _ = 4 * ((high s i * a) * (low s i * b)) := by ring
      _ ≤ 4 * ((2 * s.r) * (2 * s.r)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hx hy (mul_nonneg (low_pos s i).le hb) (by positivity)) (by norm_num)
      _ = 16 * s.r ^ 2 := by ring
  have hu : 0 ≤ errorUnit s := by unfold errorUnit; positivity
  have hz1 := hz.trans (show 16 * errorUnit s ≤ 1 by
    linarith only [(error_bounds s).2.2, hsmall, hu])
  linarith only [Real.abs_exp_sub_one_le hz1, hz]

private lemma internal_error (s : Scales n) (j : Index n) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1 / 2)
    (hj : Real.exp (-high s j / 2) ≤ 1 / base s ^ 2) :
    Real.exp (high s j * (2 * z ^ 2 - 1)) ≤ errorUnit s := by
  have hz2 : 2 * z ^ 2 - 1 ≤ -(1 / 2) := by
    nlinarith only [mul_self_le_mul_self hz hz']
  refine (Real.exp_le_exp.mpr ?_).trans (hj.trans (error_bounds s).1)
  linarith only [mul_le_mul_of_nonneg_left hz2 (high_pos s j).le]

private lemma contribution_error {c : Weights n} (hsc : ScaleEstimates s c)
    {q : DepthPair} (hq : q ∈ depthSet) (i j : Index n) (hloc : located s i q) :
    |contribution s j q - mainTerm i j| ≤ slopeError s := by
  obtain ⟨_, hlog, _, _, _, _, hD, _, hδ, _, hprod, hexp, _, _, hsep, hsupp, _⟩ := hsc
  obtain ⟨ha, hab, hb'⟩ := hq
  have hb := ha.trans hab
  have ha' := hab.trans hb'
  have hr : 1 ≤ s.r := by linarith only [s.rLarge]
  have hR : 1 ≤ base s := by linarith only [base_large s]
  have hu : 0 ≤ errorUnit s := by unfold errorUnit base; positivity
  have hj := hexp (high s j) (Or.inr (Or.inr ⟨j, rfl⟩))
  simp only [located, scaled] at hloc
  have hx : high s i * q.1 ≤ 2 * s.r := by
    linarith only [(abs_le.mp hloc.1).2, Real.log_nonneg hr, s.rLarge]
  have hy : low s i * q.2 ≤ 2 * s.r := by
    linarith only [(abs_le.mp hloc.2).2, Real.log_nonneg hr, s.rLarge]
  have hy' : s.r / 2 ≤ low s i * q.2 := by
    linarith only [(abs_le.mp hloc.2).1, hlog, hr]
  have hdeep : Real.exp (high s j * -q.2) ≤ errorUnit s := by
    have hratio : base s ^ 3 / 4 ≤ high s j / low s i :=
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ hR (by decide : 3 ≤ 5))
        (by norm_num : (0 : ℝ) ≤ 4)).trans (hsep i j)
    rw [mul_neg, ← div_mul_cancel₀ (high s j) (low_pos s i).ne', mul_assoc]
    exact (hsupp _ _ hratio hy').1.trans (error_bounds s).1
  have hnear := abs_le.mp (shallow_error s i j ha hloc.1 hx)
  have hcross := abs_le.mp (cross_error s i j ha hb hx hy (hprod i) hj.2.1
    (by linarith only [hδ, hD]))
  have hA := internal_error s j ha ha' hj.2.2.2.1
  have hB := internal_error s j hb hb' hj.2.2.2.1
  unfold contribution mainTerm depthEnergy
  rw [abs_le]
  constructor
  · linarith only [hnear.1, hcross.1, hu, (error_bounds s).2.2, Real.exp_pos (high s j * -q.2),
      Real.exp_pos (high s j * (2 * q.1 ^ 2 - 1)), Real.exp_pos (high s j * (2 * q.2 ^ 2 - 1))]
  · linarith only [hnear.2, hcross.2, hdeep, hA, hB, hu, (error_bounds s).2.2]

/-! N21. Compare the change in energy at each of the two minimizing points. -/

private def linearChange (i : Index n) (c d : Weights n) : ℝ :=
  ∑ j : Fin n, (d j - c j) * mainTerm i j.succ

private lemma mixture_sub (s : Scales n) (c d : Weights n) (t : ℝ) :
    mixture s d t - mixture s c t =
      ∑ j : Fin n, (d j - c j) * Real.exp (high s j.succ * t) := by
  unfold mixture
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
  simp [coefficient, sub_mul]

private lemma energy_sub (s : Scales n) (c d : Weights n) (q : DepthPair) :
    energyAt s d q - energyAt s c q =
      ∑ j : Fin n, (d j - c j) * contribution s j.succ q := by
  calc
    _ = depthEnergy (fun t => mixture s d t - mixture s c t) q.1 q.2 := by
      simp only [energyAt, familyEnergy, depthEnergy]
      ring
    _ = _ := by
      simp only [depthEnergy, mixture_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold contribution depthEnergy
      ring

private lemma linear_error (c d : Weights n) (i : Index n) (q : DepthPair)
    (hq : ∀ j, |contribution s j q - mainTerm i j| ≤ slopeError s) :
    |energyAt s d q - energyAt s c q - linearChange i c d| ≤
      n * slopeError s * ‖d - c‖ := by
  rw [energy_sub, linearChange, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, slopeError s * ‖d - c‖ := by
      apply Finset.sum_le_sum
      intro j _
      have hj : |d j - c j| ≤ ‖d - c‖ := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (d - c) j
      rw [← mul_sub, abs_mul, mul_comm]
      exact mul_le_mul (hq j.succ) hj (abs_nonneg _) ((abs_nonneg _).trans (hq j.succ))
    _ = _ := by simp [mul_assoc]

private lemma minimum_error (hp : RegionFamily s p)
    (hu : ∀ c ∈ weightBox n, ∀ i j, |contribution s j (p c i) - mainTerm i j| ≤ slopeError s)
    {c d : Weights n} (hc : c ∈ weightBox n) (hd : d ∈ weightBox n) (i : Index n) :
    |minimumValue s p d i - minimumValue s p c i - linearChange i c d| ≤
      n * slopeError s * ‖d - c‖ := by
  have hmc := ((hp c hc).1 i).1
  have hmd := ((hp d hd).1 i).1
  unfold minimumValue
  rw [abs_le]
  constructor
  · have hlo := (abs_le.mp (linear_error c d i _ (hu d hd i))).1
    linarith only [hlo, hmc.2 _ hmd.1]
  · have hup := (abs_le.mp (linear_error c d i _ (hu c hc i))).2
    linarith only [hup, hmd.2 _ hmc.1]

private lemma adjacent_change (c d : Weights n) (i : Fin n) :
    linearChange i.castSucc c d - linearChange i.succ c d = 2 * (d i - c i) := by
  unfold linearChange
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [mainTerm, ite_eq_left Fin.castSucc_lt_succ, ite_eq_right (lt_irrefl _)]
    ring
  · intro j _ hji
    have hij : i.castSucc < j.succ ↔ i.succ < j.succ := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      omega
    simp only [mainTerm, hij, sub_self]

private lemma gap_error (hp : RegionFamily s p)
    (hu : ∀ c ∈ weightBox n, ∀ i j, |contribution s j (p c i) - mainTerm i j| ≤ slopeError s)
    {c d : Weights n} (hc : c ∈ weightBox n) (hd : d ∈ weightBox n) (i : Fin n) :
    |energyGaps s p d i - energyGaps s p c i - 2 * (d i - c i)| ≤
      2 * n * slopeError s * ‖d - c‖ := by
  have hx := abs_le.mp (minimum_error hp hu hc hd i.castSucc)
  have hy := abs_le.mp (minimum_error hp hu hc hd i.succ)
  rw [← adjacent_change, energyGaps, energyGaps, abs_le]
  constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]

/-- N20–N21. The high-exponent coefficients are close to step functions of
the region index, so adjacent minimum values have a uniform finite increment bound. -/
theorem n10 : n10Spec := by
  intro n s p hsc hp
  have hu : ∀ c ∈ weightBox n, ∀ i j, |contribution s j (p c i) - mainTerm i j| ≤ slopeError s := by
    intro c hc i j
    have hi := (hp c hc).1 i
    exact contribution_error (hsc c hc) hi.1.1.1 i j hi.2.2.2.2
  exact ⟨hu, fun _ hc _ hd i => gap_error hp hu hc hd i⟩

end

end FivePointMonotone.Solutions.PhaseDiagram.N
