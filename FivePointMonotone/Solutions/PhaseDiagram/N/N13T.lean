import FivePointMonotone.TaskStatements.PhaseDiagram.Phases
import FivePointMonotone.Solutions.PhaseDiagram.N.N13T.UnitCube

namespace FivePointMonotone.Solutions.PhaseDiagram.N

open FivePointMonotone.PhaseDiagram.Phases
open N13T

/-- A clipped step can fix a coordinate only if the step is zero, since
the two endpoint conditions rule out outward steps. -/
private lemma step_eq_zero {x d : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hlo : x = 0 → 0 ≤ d) (hhi : x = 1 → d ≤ 0)
    (hfix : max 0 (min 1 (x + d)) = x) : d = 0 := by
  apply le_antisymm
  · rcases min_le_iff.mp ((le_max_right _ _).trans hfix.le) with h | h
    · exact hhi (le_antisymm hx.2 h)
    · exact (add_le_iff_nonpos_right x).mp h
  · rcases le_max_iff.mp hfix.ge with h | h
    · exact hlo (le_antisymm h hx.1)
    · exact (le_add_iff_nonneg_right x).mp (h.trans (min_le_right _ _))

/-- Poincaré–Miranda on a finite box (N25). We take the step in unit-cube
coordinates and only use the affine map to evaluate G on the given box. -/
theorem n13t : n13tSpec := by
  intro k lo hi G hbox hG hlo hhi
  let A (x : @unit_cube k) (i : Fin k) := lo i + (hi i - lo i) * x.1 i
  have hA (x : @unit_cube k) : A x ∈ finiteBox lo hi := by
    intro i
    have hd := sub_nonneg.mpr (hbox i).le
    refine ⟨le_add_of_nonneg_right (mul_nonneg hd (x.2.1 i)), ?_⟩
    exact (add_le_add_right (mul_le_of_le_one_right hd (x.2.2 i)) (lo i)).trans_eq
      (add_sub_cancel _ _)
  have hcoord (i : Fin k) : Continuous (fun x : @unit_cube k => x.1 i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hAc : Continuous A :=
    continuous_pi fun i => continuous_const.add (continuous_const.mul (hcoord i))
  have hGA := hG.comp_continuous hAc hA
  let T (x : @unit_cube k) (i : Fin k) := max 0 (min 1 (x.1 i + G (A x) i))
  have hT (x : @unit_cube k) : T x ∈ unit_cube :=
    ⟨fun _ => le_max_left _ _, fun _ => max_le zero_le_one (min_le_left _ _)⟩
  have hTc : Continuous T :=
    continuous_pi fun i => continuous_const.max (continuous_const.min
      ((hcoord i).add ((continuous_apply i).comp hGA)))
  let f : C(@unit_cube k, @unit_cube k) := ⟨fun x => ⟨T x, hT x⟩, hTc.subtype_mk hT⟩
  obtain ⟨x, hx⟩ := fixed_point_unit_cube f
  refine ⟨A x, hA x, ?_⟩
  -- For k = 0 the coordinatewise conclusion is vacuous.
  funext i
  refine step_eq_zero (x := x.1 i) ⟨x.2.1 i, x.2.2 i⟩ ?_ ?_
    (congrFun (congrArg Subtype.val hx) i)
  · intro h
    exact hlo _ (hA x) i (by simp [A, h])
  · intro h
    exact hhi _ (hA x) i (by simp [A, h])

end FivePointMonotone.Solutions.PhaseDiagram.N
