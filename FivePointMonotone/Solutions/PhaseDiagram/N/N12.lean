import FivePointMonotone.TaskStatements.PhaseDiagram.Phases
import FivePointMonotone.Solutions.Foundation.F1
import FivePointMonotone.Solutions.Foundation.F7
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Choose

namespace FivePointMonotone.Solutions.PhaseDiagram.N

open FivePointMonotone.Foundation FivePointMonotone.Main
open FivePointMonotone.Solutions.Foundation
open FivePointMonotone.PhaseDiagram.Phases
open scoped BigOperators ContDiff

noncomputable section

variable {n : ℕ} {s : Scales n} {c : Weights n}

/-! ### Complete monotonicity of the physical potential -/

/-- The order-`m` derivative of one Gaussian in the squared chord variable. -/
private def termD (l : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  (-(l / 2)) ^ m * Real.exp (l * (1 - u / 2))

private lemma termD_deriv (l : ℝ) (m : ℕ) (u : ℝ) :
    HasDerivAt (termD l m) (termD l (m + 1) u) u := by
  have h := (((hasDerivAt_id' u).div_const 2).const_sub 1).const_mul l
  unfold termD
  convert! h.exp.const_mul ((-(l / 2)) ^ m) using 1
  rw [pow_succ]
  ring

private lemma termD_pos {l : ℝ} (hl : 0 < l) (m : ℕ) (u : ℝ) :
    0 < (-1 : ℝ) ^ m * termD l m u := by
  rw [termD, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul]
  exact mul_pos (pow_pos (half_pos hl) _) (Real.exp_pos _)

private def gaussianD (s : Scales n) (c : Weights n) (m : ℕ) (u : ℝ) : ℝ :=
  termD (bigExponent s) m u + (∑ i, termD (low s i) m u) +
    ∑ i, coefficient c i * termD (high s i) m u

private lemma gaussianD_deriv (s : Scales n) (c : Weights n) (m : ℕ) (u : ℝ) :
    HasDerivAt (gaussianD s c m) (gaussianD s c (m + 1) u) u := by
  unfold gaussianD
  refine ((termD_deriv _ _ _).fun_add (HasDerivAt.fun_sum ?_)).fun_add
    (HasDerivAt.fun_sum ?_)
  · exact fun i _ => termD_deriv (low s i) m u
  · exact fun i _ => (termD_deriv (high s i) m u).const_mul (coefficient c i)

private lemma gaussian_iterate (s : Scales n) (c : Weights n) (m : ℕ) :
    deriv^[m] (gaussian s c) = gaussianD s c m := by
  induction m with
  | zero =>
    funext u
    simp [gaussian, mixture, gaussianD, termD]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    exact funext fun u => (gaussianD_deriv s c m u).deriv

private lemma gaussian_positive (s : Scales n) (hc : c ∈ weightBox n) :
    PositiveHalfline (gaussian s c) := by
  have hb : 0 < base s := Real.exp_pos _
  have hw (i : Index n) : 0 < coefficient c i := by
    unfold coefficient
    split
    · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 9 / 10) (hc _).1
    · exact zero_lt_one
  have hsign (m : ℕ) (u : ℝ) : 0 < (-1 : ℝ) ^ m * deriv^[m] (gaussian s c) u := by
    rw [gaussian_iterate, gaussianD, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (termD_pos (pow_pos hb _) m u) (Finset.sum_nonneg ?_))
      (Finset.sum_nonneg ?_)
    · intro i _
      have hl : 0 < low s i :=
        mul_pos (lt_of_lt_of_le (by norm_num) (s.alpha_mem i).1) (pow_pos hb _)
      exact (termD_pos hl m u).le
    · intro i _
      have hh : 0 < high s i :=
        mul_pos (lt_of_lt_of_le (by norm_num) (s.beta_mem i).1) (pow_pos hb _)
      rw [mul_left_comm]
      exact (mul_pos (hw i) (termD_pos hh m u)).le
  refine ⟨?_, fun m u _ => (hsign m u).le, ?_⟩
  · apply ContDiff.contDiffOn
    apply contDiff_of_differentiable_iteratedDeriv
    intro m _
    rw [iteratedDeriv_eq_iterate, gaussian_iterate]
    exact fun u => (gaussianD_deriv s c m u).differentiableAt
  · have hanti : StrictAnti (gaussian s c) := strictAnti_of_deriv_neg fun u => by
      simpa using hsign 1 u
    exact ⟨1, 2, zero_lt_one, by norm_num, (hanti (by norm_num : (1 : ℝ) < 2)).ne'⟩

private lemma pullback_gaussian (s : Scales n) (c : Weights n) :
    pullbackPotential (gaussian s c) = mixture s c := by
  funext t
  unfold pullbackPotential gaussian
  rw [show 1 - (2 - 2 * t) / 2 = t by ring]

/-! ### Passing between regional minima and global congruence classes -/

private lemma family_iff (s : Scales n) (c : Weights n) (q : DepthPair) :
    FamilyMinimizer (mixture s c) q.1 q.2 ↔ MinimizesOn (energyAt s c) depthSet q :=
  ⟨fun h => ⟨h.1, fun r hr => h.2 r.1 r.2 hr⟩,
    fun h => ⟨h.1, fun a b hab => h.2 (a, b) hab⟩⟩

/-- The classification and N09 assign each spherical minimizer a lowest region. -/
private lemma lowest_region {q : Index n → DepthPair} {X : Config}
    (hclass : HighClassification (mixture s c)) (hq : RegionalMinimizers s c q)
    (hX : IsMinimizer (mixture s c) X) :
    ∃ i, Congruent X (depthConfig (q i).1 (q i).2) ∧
      ∀ j, energyAt s c (q i) ≤ energyAt s c (q j) := by
  obtain ⟨a, b, hab, hcong⟩ := (hclass.2.2 X hX.1).mp hX
  obtain ⟨i, hi, hmin⟩ := (hq.2.2 (a, b)).mp ((family_iff s c (a, b)).mp hab)
  exact ⟨i, by rw [← hi]; exact hcong, hmin⟩

private lemma congruent_of_common {X Y Z : Config} (hX : Congruent X Z)
    (hY : Congruent Y Z) : Congruent X Y := by
  obtain ⟨π, hπ⟩ := (f7.congruent_iff X Z).mp hX
  obtain ⟨σ, hσ⟩ := (f7.congruent_iff Y Z).mp hY
  refine (f7.congruent_iff X Y).mpr ⟨π.trans σ.symm, fun i j => ?_⟩
  simp only [Equiv.trans_apply, hπ, hσ, Equiv.apply_symm_apply]

variable {p : Weights n → Index n → DepthPair}

/-- Vanishing adjacent gaps force every region to be lowest, also for one region. -/
private lemma witness_of_balanced (classified : PositiveHalfLineClassification)
    (identify : n01Spec) (hp : RegionalMinimizers s c (p c))
    (hstat : StationaryLocation s c) (hc : Balanced s p c) :
    GaussianWitness s c (p c) := by
  have hg := gaussian_positive s hc.1
  have hclass := classified _ hg
  rw [pullback_gaussian] at hclass
  have heq (i : Index n) : minimumValue s p c 0 = minimumValue s p c i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih => exact ih.trans (sub_eq_zero.mp (hc.2 j))
  have hmin (i : Index n) : FamilyMinimizer (mixture s c) (p c i).1 (p c i).2 :=
    (family_iff s c (p c i)).mpr ((hp.2.2 _).mpr
      ⟨i, rfl, fun j => ((heq i).symm.trans (heq j)).le⟩)
  refine ⟨hc.1, hg, ?_, ?_⟩
  · unfold Representatives
    rw [pullback_gaussian]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      obtain ⟨ha, hab, hb⟩ := (hmin i).1
      have hv : Valid (depthConfig (p c i).1 (p c i).2) :=
        f1.depthValid _ _ (by rw [abs_of_nonneg ha]; linarith)
          (by rw [abs_of_nonneg (ha.trans hab)]; linarith)
      exact (hclass.2.2 _ hv).mpr ⟨_, _, hmin i,
        (f7.congruent_iff _ _).mpr ⟨Equiv.refl _, fun _ _ => rfl⟩⟩
    · intro i j hcong
      obtain ⟨h₁, h₂⟩ := identify _ _ _ _ (hclass.2.1 _ _ (hmin i))
        (hclass.2.1 _ _ (hmin j)) hcong
      exact hp.2.1 (Prod.ext h₁ h₂)
    · intro X hX
      obtain ⟨i, hi, _⟩ := lowest_region hclass hp hX
      exact ⟨i, hi⟩
  · intro i
    obtain ⟨_, ha, hab, hb, _, _, hloc⟩ := hstat i _ (hp.1 i).1
    exact ⟨ha, hab, hb, (hp.1 i).2.2.2.1, hloc⟩

/-- A full set of inequivalent representatives must use every regional minimum. -/
private lemma balanced_of_exact (classified : PositiveHalfLineClassification)
    (hp : RegionalMinimizers s c (p c)) (hc : c ∈ weightBox n)
    (hexact : ExactPhases (gaussian s c) (n + 1)) : Balanced s p c := by
  obtain ⟨X, hX, hsep, _⟩ := hexact
  have hclass := classified _ (gaussian_positive s hc)
  rw [pullback_gaussian] at hclass hX
  choose σ hcong hlow using fun i => lowest_region hclass hp (hX i)
  have hinj : Function.Injective σ := by
    intro i j hij
    apply hsep
    exact congruent_of_common (hcong i) (by rw [hij]; exact hcong j)
  have hle (i j : Index n) : minimumValue s p c i ≤ minimumValue s p c j := by
    obtain ⟨k, rfl⟩ := Finite.surjective_of_injective hinj i
    exact hlow k j
  exact ⟨hc, fun i => sub_eq_zero.mpr (le_antisymm (hle i.castSucc i.succ)
    (hle i.succ i.castSucc))⟩

/-- Exact coexistence and uniqueness of the weights for any prescribed scales. -/
theorem n12 : n12Spec := by
  intro classified identify h07 h08 h09 h06 h10 h11 n s
  have hscale := h06 n s
  have hregion (c) (hc : c ∈ weightBox n) := h07 n s c hc (hscale c hc)
  have hstat (c) (hc : c ∈ weightBox n) := h08 n s c hc (hscale c hc) (hregion c hc)
  have hmin (c) (hc : c ∈ weightBox n) :=
    h09 n s c hc (hscale c hc) (hregion c hc) (hstat c hc)
  choose! p hp using hmin
  obtain ⟨c, hc, _, huniq, _⟩ := h11 n s p hscale hregion hp (h10 n s p hscale hp)
  refine ⟨c, p c, witness_of_balanced classified identify (hp c hc.1) (hstat c hc.1) hc, ?_⟩
  exact fun d hd hexact => huniq d (balanced_of_exact classified (hp d hd) hd hexact)

end

end FivePointMonotone.Solutions.PhaseDiagram.N
