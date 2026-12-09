import FivePointMonotone.Solutions.PhaseDiagram.Domain.N13.Signs
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N13.Cone

/-!
# PD-N13. Radial equal-energy signs on the outer region

The polynomial minorant gives a cone containing every equal-energy
competitor on the radial branch. The separated divided differences then
give all three signs, including on the portion of the cone near the square.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain
open FivePointMonotone.PhaseDiagram.Domain Set

-- Check each radial strip separately to keep kernel memory bounded.
private theorem verified : N12.tiles.all N13.testTile = true := by
  simp only [N12.tiles, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' first | apply And.intro | decide +kernel

theorem n13 : n13Spec := by
  intro t l₀ s₀ l₁ ht hs₀ s hs l p hp _
  have h : s ∈ Icc (15095/100000) (15778/100000) :=
    ⟨(show (15095/100000:ℝ) ≤ 15095585984/10^11 by norm_num).trans (ht.1.1.trans hs.1),
     (hs.2.trans hs₀.1.2).trans (by norm_num)⟩
  have hk := N13.k_nonneg hs₀ ⟨h.1,hs.2⟩ hp
  have hc := N13.checks_of_tests verified h hp.2.2.2.2.1 hp.2.2.2.2.2.1
  exact N13.signs h hp hc (N13.cone h hp hk)

end FivePointMonotone.Solutions.PhaseDiagram.Domain
