import FivePointMonotone.Solutions.PhaseDiagram.Domain.N14.Grid

/-!
# Powers of order 25 through 79

Split at a = 0.019. Below the split the product is at most 0.0095.
Above it, the factor (1-a) is at most 0.981. On either piece the moment
difference and the square kernel are separately positive.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N14
open FivePointMonotone.PhaseDiagram.Domain Set Fixed

private def momentBox (n : ℕ) (a b z : Box) :=
  2*(1-a).pow n + 2*(1-b).pow n + 4*(1+z).pow n +
    (2*a.pow 2).pow n + (2*b.pow 2).pow n

private def passed (n : ℕ) :=
  let sq := momentBox n sBox sBox (sBox.pow 2)
  let B := grid 345000 500000
  (kernelBox n sBox).pos &&
    (momentBox n (grid 0 19000) B (grid 0 9500)).lt sq &&
    (momentBox n (grid 19000 44000) B (grid 0 15000)).lt sq

set_option maxHeartbeats 4000000 in
private theorem checked : ((List.range 55).all fun i => passed (i+25)) = true := by decide +kernel

private lemma hold_moment {a b : ℝ} {A B Z : Box}
    (ha : Holds A a) (hb : Holds B b) (hz : Holds Z (a*b)) (n : ℕ) :
    Holds (momentBox n A B Z) (momentAt n (a,b)) := by
  have e : momentAt n (a,b) = 2*(1-a)^n + 2*(1-b)^n + 4*(1+a*b)^n +
      (2*a^2)^n + (2*b^2)^n := by
    simp only [momentAt, familyEnergy, FivePointMonotone.Foundation.depthEnergy,
      ← sub_eq_add_neg, add_sub_cancel]
  rw [e]
  exact ((((Holds.two.mul ((Holds.one.sub ha).pow n)).add
    (Holds.two.mul ((Holds.one.sub hb).pow n))).add
    (four.mul ((Holds.one.add hz).pow n))).add
    ((Holds.two.mul (ha.pow 2)).pow n)).add ((Holds.two.mul (hb.pow 2)).pow n)

lemma tail {s β : ℝ} {p : Param} (hs : Depth s)
    (ha : p.1 ∈ Icc (coord 0) (coord 44000)) (hb : p.2 ∈ Icc (coord 345000) (coord 500000))
    (hz : z p < 15/1000) (hβ : 0 < β) {n : ℕ} (hn : 25 ≤ n) (hn' : n ≤ 79) :
    0 < momentAt n (square s) - momentAt n p + β*n*momentKernel n (square s) := by
  have h := List.all_eq_true.mp checked (n-25) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hn] at h
  simp only [passed, Bool.and_eq_true] at h
  have hK := (hold_kernel (hold_depth hs) n).positive h.1.1
  have hS := hold_depth hs
  have hsq : Holds (sBox.pow 2) (s*s) := by rw [← sq]; exact hS.pow 2
  have hs' := hold_moment hS hS hsq n
  have hz₀ : coord 0 ≤ p.1*p.2 := by
    rw [show coord 0 = 0 by norm_num [coord]]
    exact mul_nonneg ((show 0 ≤ coord 0 by norm_num [coord]).trans ha.1)
      ((show 0 ≤ coord 345000 by norm_num [coord]).trans hb.1)
  have hm : momentAt n p < momentAt n (square s) := by
    rcases le_total p.1 (coord 19000) with h₁ | h₁
    · have hz' : p.1*p.2 ≤ coord 9500 := by
        have e := mul_le_mul h₁ hb.2 ((show 0 ≤ coord 345000 by norm_num [coord]).trans hb.1)
          (show 0 ≤ coord 19000 by unfold coord; positivity)
        exact e.trans (by norm_num [coord])
      exact (hold_moment (hold_grid ⟨ha.1,h₁⟩) (hold_grid hb)
        (hold_grid ⟨hz₀,hz'⟩) n).lt hs' h.1.2
    · have hz' : p.1*p.2 ≤ coord 15000 := hz.le.trans (by norm_num [coord])
      exact (hold_moment (hold_grid ⟨h₁,ha.2⟩) (hold_grid hb)
        (hold_grid ⟨hz₀,hz'⟩) n).lt hs' h.2
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr hm) (by positivity)

end FivePointMonotone.Solutions.PhaseDiagram.Domain.N14
