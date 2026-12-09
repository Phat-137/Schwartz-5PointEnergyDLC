import FivePointMonotone.TaskStatements.PhaseDiagram.Phases
import Mathlib.Topology.MetricSpace.Contracting

namespace FivePointMonotone.Solutions.PhaseDiagram.N

open FivePointMonotone.PhaseDiagram.Phases
open Set Function
open scoped NNReal

variable {n : ℕ} {s : Scales n} {p : Weights n → Index n → DepthPair}

/-- Using the sup norm also handles the singleton box when there are no free weights. -/
private lemma weightBox_eq_closedBall (n : ℕ) :
    weightBox n = Metric.closedBall (1 : Weights n) (1 / 10) := by
  ext c
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by norm_num)]
  change (∀ i, c i ∈ Icc (9 / 10) (11 / 10)) ↔ _
  apply forall_congr'
  intro i
  rw [Pi.sub_apply, Pi.one_apply, Real.norm_eq_abs, abs_le, mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private lemma coefficient_one (i : Index n) : coefficient (1 : Weights n) i = 1 := by
  simp [coefficient]

/-- At the center, the number of indices strictly above i cancels its rank. -/
private lemma level_one (s : Scales n) (i : Index n) :
    level s 1 i = 4 * totalWeight (1 : Weights n) + 2 * ((n + 1 : ℕ) + (n : ℝ)) := by
  have h : Finset.univ.filter (fun j : Index n => i < j) = Finset.Ioi i := by
    ext j
    simp
  simp only [level, coefficient_one, Finset.sum_boole, h, Fin.card_Ioi, Nat.add_sub_cancel,
    Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
  ring

private lemma minimum_one_bounds (hr : RegionEstimate s 1)
    (hp : RegionalMinimizers s 1 (p 1)) (i : Index n) :
    level s 1 i - lowerError s ≤ minimumValue s p 1 i ∧
      minimumValue s p 1 i ≤ level s 1 i + upperError s := by
  have hmin := (hp.1 i).1
  obtain ⟨hi, htotal⟩ := hr.2.2.1 i _ hmin
  refine ⟨?_, hi⟩
  have hlo := hr.2.2.2.1 i _ hmin.1 (hi.trans htotal.le)
  rw [coefficient_one] at hlo
  have ha : 0 ≤ (p 1 i).1 := hmin.1.1.1
  have hb : 0 ≤ (p 1 i).2 := ha.trans hmin.1.1.2.1
  have hbig : 0 ≤ bigExponent s := by unfold bigExponent base; positivity
  have hexp := Real.one_le_exp_iff.mpr (mul_nonneg hbig (mul_nonneg ha hb))
  unfold minimumValue
  linarith only [hlo, hexp, Real.exp_pos (-(scaled s i (p 1 i)).1),
    Real.exp_pos (-(scaled s i (p 1 i)).2)]

private lemma center_shift (hr : RegionEstimate s 1) (hp : RegionalMinimizers s 1 (p 1))
    (hD : 0 ≤ upperError s) (hED : lowerError s < upperError s) :
    dist (balanceMap s p 1) 1 ≤ upperError s := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hD]
  intro i
  have ha := minimum_one_bounds hr hp i.castSucc
  have hb := minimum_one_bounds hr hp i.succ
  rw [level_one] at ha hb
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  unfold balanceMap energyGaps
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hED]

private lemma rate_lt_quarter (s : Scales n) (hδ : 0 < slopeError s)
    (hD : upperError s < 1 / 100) : (n : ℝ) * slopeError s < 1 / 4 := by
  have hn : (n : ℝ) ≤ s.r := by linarith [s.rCount, Nat.cast_nonneg (α := ℝ) n]
  calc
    (n : ℝ) * slopeError s ≤ s.r * slopeError s := mul_le_mul_of_nonneg_right hn hδ.le
    _ = upperError s := by
      unfold slopeError upperError
      rw [← mul_div_assoc, ← pow_succ']
    _ < 1 / 4 := by linarith

private lemma balance_dist (hw : WeightDifference s p) (hδ : 0 < slopeError s)
    {c d : Weights n} (hc : c ∈ weightBox n) (hd : d ∈ weightBox n) :
    dist (balanceMap s p c) (balanceMap s p d) ≤ (n : ℝ) * slopeError s * dist c d := by
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h := abs_le.mp (hw.2 d hd c hc i)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  unfold balanceMap
  constructor <;> linarith only [h.1, h.2]

private lemma balanced_iff_fixed {c : Weights n} (hc : c ∈ weightBox n) :
    Balanced s p c ↔ IsFixedPt (balanceMap s p) c := by
  constructor
  · intro h
    funext i
    simp [balanceMap, h.2 i]
  · intro h
    refine ⟨hc, fun i => ?_⟩
    have hi := congrFun h.eq i
    unfold balanceMap at hi
    linarith

/-- N22. The finite gap estimate makes the balancing map a contraction of the
closed weight box into its interior, with the prescribed a priori error bound. -/
theorem n11 : n11Spec := by
  intro n s p hsc hreg hfamily hdiff
  have h1 : (1 : Weights n) ∈ weightBox n := by
    rw [weightBox_eq_closedBall]
    exact Metric.mem_closedBall_self (by norm_num)
  obtain ⟨_, _, _, _, hE, hED, hD, hδ, _⟩ := hsc 1 h1
  have hcenter := center_shift (hreg 1 h1) (hfamily 1 h1) (hE.trans hED).le hED
  let q : ℝ≥0 := ⟨(n : ℝ) * slopeError s, by positivity⟩
  have hq : (q : ℝ) < 1 / 4 := rate_lt_quarter s hδ hD
  have hinner : MapsTo (balanceMap s p) (weightBox n) (interior (weightBox n)) := by
    intro c hc
    have hc' : dist c 1 ≤ 1 / 10 := by rwa [weightBox_eq_closedBall, Metric.mem_closedBall] at hc
    rw [weightBox_eq_closedBall]
    apply Metric.ball_subset_interior_closedBall
    rw [Metric.mem_ball]
    calc
      dist (balanceMap s p c) 1 ≤ dist (balanceMap s p c) (balanceMap s p 1) +
          dist (balanceMap s p 1) 1 := dist_triangle _ _ _
      _ ≤ (q : ℝ) * (1 / 10) + upperError s :=
        add_le_add ((balance_dist hdiff hδ hc h1).trans
          (mul_le_mul_of_nonneg_left hc' q.coe_nonneg)) hcenter
      _ < 1 / 10 := by linarith
  have hself : MapsTo (balanceMap s p) (weightBox n) (weightBox n) :=
    fun _ hc => interior_subset (hinner hc)
  have hclosed : IsClosed (weightBox n) := by
    rw [weightBox_eq_closedBall]
    exact Metric.isClosed_closedBall
  let : CompleteSpace (weightBox n) := hclosed.isComplete.completeSpace_coe
  let : Nonempty (weightBox n) := ⟨⟨1, h1⟩⟩
  have hcon : ContractingWith q (hself.restrict _ _ _) :=
    ⟨NNReal.coe_lt_one.mp (by linarith),
      LipschitzWith.of_dist_le_mul fun c d => balance_dist hdiff hδ c.2 d.2⟩
  let cStar := hcon.fixedPoint _
  have hfixed : IsFixedPt (balanceMap s p) cStar.val :=
    congrArg Subtype.val hcon.fixedPoint_isFixedPt.eq
  refine ⟨cStar, (balanced_iff_fixed cStar.2).mpr hfixed, ?_, ?_, ?_⟩
  · exact hfixed.eq ▸ hinner cStar.2
  · intro c hc
    have h : IsFixedPt (hself.restrict _ _ _) ⟨c, hc.1⟩ :=
      Subtype.ext ((balanced_iff_fixed hc.1).mp hc).eq
    exact congrArg Subtype.val (hcon.fixedPoint_unique h)
  · intro j
    -- Restriction preserves every iterate starting in the box.
    have h := hcon.apriori_dist_iterate_fixedPoint_le ⟨1, h1⟩ j
    rw [hself.iterate_restrict, Subtype.dist_eq, Subtype.dist_eq, dist_comm (1 : Weights n),
      dist_eq_norm, dist_eq_norm, mul_comm _ ((q : ℝ) ^ j), mul_div_right_comm] at h
    exact h

end FivePointMonotone.Solutions.PhaseDiagram.N
