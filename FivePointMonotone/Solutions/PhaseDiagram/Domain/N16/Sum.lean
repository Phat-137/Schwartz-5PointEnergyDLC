import FivePointMonotone.Solutions.PhaseDiagram.Domain.N16.Geometry

/-!
# Summing a consecutive chain of trapezoids

The horizontal bands are open below and closed above. For the lower
bound only the inner trapezoid needs to be measurable. The upper bound
uses subadditivity.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N16
open FivePointMonotone.PhaseDiagram.Domain Set MeasureTheory
open scoped ENNReal

noncomputable section

def area (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((n:ℝ)/(2*10^14))

theorem area_add (m n : ℕ) : area (m+n) = area m + area n := by
  unfold area
  rw [Nat.cast_add,add_div,ENNReal.ofReal_add] <;> positivity

lemma polygon_area {v u w : Edge} (hv : v.start < v.stop) (hw : u.below w) :
    volume (polygon v u w) = area (weight v u w) := by
  unfold polygon
  rw [volume_trap (coord_strict hv) (coord_mono hw.1) (coord_mono hw.2)]
  unfold area weight coord
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hv.le,Nat.cast_sub hw.1,Nat.cast_sub hw.2]
  congr 1
  ring

lemma polygon_measurable (v u w : Edge) : MeasurableSet (polygon v u w) :=
  measurableSet_trap ..

private lemma split_portion (H : Set Param) {i j k : ℕ} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    portion H i k = portion H i j ∪ portion H j k := by
  ext p
  rw [portion,← Ioc_union_Ioc_eq_Ioc (coord_mono h₁) (coord_mono h₂)]
  exact and_or_left

private lemma portion_mono (H : Set Param) (i j : ℕ) : portion H i j ⊆ H := fun _ h => h.1

theorem sum_bounds {s : ℝ} {L : ℝ → ℝ} {i : ℕ} {rs : List Row}
    (hs : Depth s) (hl : Exponent (L s)) (hc : chain i rs = true)
    (hv : rs.all Row.valid = true) :
    area (total Row.lower rs) ≤ volume (portion (softDeletion L s) i 5000000) ∧
    volume (portion (softDeletion L s) i 5000000) ≤ area (total Row.upper rs) := by
  induction rs generalizing i with
  | nil =>
    simp only [chain,decide_eq_true_eq] at hc
    subst i
    simp [portion,total,area]
  | cons r rs ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at hc
    simp only [List.all_cons,Bool.and_eq_true] at hv
    rw [hc.1]
    obtain ⟨lh,uh⟩ := ih hc.2 hv.2
    have hr := verified hv.1
    obtain ⟨lin,uin⟩ := sandwich hs hl hr
    have hw : r.left.below r.right :=
      ⟨hr.left.1.trans (hr.middle.1.trans hr.right.1),
        hr.left.2.trans (hr.middle.2.trans hr.right.2)⟩
    have lin_area := polygon_area hr.increasing hr.middle
    have uin_area := polygon_area hr.increasing hw
    rw [split_portion _ hr.increasing.le hr.end_le, total, total, area_add, area_add,
      Row.lower, Row.upper, ← lin_area, ← uin_area]
    constructor
    · have hd : Disjoint (portion (softDeletion L s) r.band.stop 5000000)
          (polygon r.band r.innerLeft r.innerRight) :=
        disjoint_left.mpr fun _ h h' => h.2.1.not_ge h'.1.2
      refine (add_le_add le_rfl lh).trans ?_
      rw [add_comm,← measure_union hd (polygon_measurable ..),union_comm]
      exact measure_mono (union_subset_union lin (Subset.refl _))
    · exact (measure_union_le _ _).trans (add_le_add (measure_mono uin) uh)

theorem lower_bound {s : ℝ} {L : ℝ → ℝ} {n : ℕ}
    (h : area n ≤ volume (portion (softDeletion L s) 3504050 5000000)) :
    area n ≤ volume (softDeletion L s) := h.trans (measure_mono (portion_mono _ _ _))

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N16
