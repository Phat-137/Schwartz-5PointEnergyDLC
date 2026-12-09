import FivePointMonotone.Solutions.PhaseDiagram.Domain.N12.Certificate

/-!
# PD-N12. The radial equal-energy signs near the diagonal

On the positive radial branch, the equal-energy cone bounds (mean p - s)/w p.
The interval certificate tests the three rescaled signs throughout this cone.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain
open FivePointMonotone.PhaseDiagram.Domain Set

theorem n12 : n12Spec := by
  intro t l₀ s₀ l₁ ht hs₀ s hs l p hk hp hn
  have h : s ∈ Icc (15095/100000) (15778/100000) :=
    ⟨(show (15095/100000:ℝ) ≤ 15095585984/10^11 by norm_num).trans (ht.1.1.trans hs.1),
     (hs.2.trans hs₀.1.2).trans (by norm_num)⟩
  have hc := N12.checks h hp.2.2.2.2.1 hp.2.2.2.2.2.1
  exact N12.signs_of_checks (by linarith only [h.1]) hc hk hp hn

end FivePointMonotone.Solutions.PhaseDiagram.Domain
