import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Derivatives
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.BoxesCore

/-!
# Geometric restrictions and the multiplier on a root chart
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open FivePointMonotone.PhaseDiagram.Domain Fixed Eval

theorem core_facts {c : Cell} (hc : core c = true) {a b l : ℝ}
    (ha : |a - real c.a| ≤ real c.u) (hb : |b - real c.b| ≤ real c.d)
    (hl : |l - real c.l| ≤ real c.v) :
    (0 < a ∧ a < b ∧ a + b < 1 / 2 ∧ a ≤ 151/1000 ∧ z (a,b) < 33/1000) ∧
    0 < l ∧ 0 < deriv (fun t => kernel t (a,b)) l ∧ Holds c.Q (boundaryBeta (a,b) l) := by
  have h : c.broad = true := (Bool.and_eq_true_iff.mp hc).2
  simp only [Cell.broad, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := h
  have hX : Holds c.X a := hold_span ha
  have hY : Holds c.Y b := hold_span hb
  have hZ : Holds c.Z l := hold_span hl
  have hab := hX.lt hY h₂
  have hA : Holds (151/1000) (151/1000) := by
    change Holds (Box.lit 151/Box.lit 1000) _
    simpa using (Holds.num 151).div (Holds.num 1000)
  have hP : Holds (33/1000) (33/1000) := by
    change Holds (Box.lit 33/Box.lit 1000) _
    simpa using (Holds.num 33).div (Holds.num 1000)
  have hD := hold_Hl hX hY hZ
  rw [kernel_deriv hab, beta_eq hab]
  exact ⟨⟨hX.positive h₁, hab, (hX.add hY).lt (Holds.one.div Holds.two) h₃,
    hX.le hA h₄, (hX.mul hY).lt hP h₅⟩, hZ.positive h₆, div_pos (hD.positive h₇) (sub_pos.mpr hab),
    ((hold_Gl hX hY hZ).neg.mul (hY.sub hX)).div (hZ.mul hD)⟩

end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
