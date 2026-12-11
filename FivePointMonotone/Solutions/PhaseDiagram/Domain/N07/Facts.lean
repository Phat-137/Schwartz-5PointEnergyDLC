import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.System
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.AnalyticIdentity

/-! # Physical bounds on the normalized root chart -/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
open FivePointMonotone.PhaseDiagram.Domain Fixed

namespace Eval

def QBox (r d l : Box) : Box :=
  -GlBox r d l * (1/2-d-r*d) / (l*HlBox r d l)

def broad (r d l : Box) : Bool :=
  r.pos && r.lt 1 && (r*d).lt (1/2-d) && (r*d).le (151/1000) &&
    (r*d*(1/2-d)).lt (33/1000) && l.pos && (HlBox r d l).pos

private theorem aCap : Holds (151/1000) (151/1000) := by
  change Holds (Box.lit 151 / Box.lit 1000) _
  exact (Holds.num 151).div (Holds.num 1000)

private theorem productCap : Holds (33/1000) (33/1000) := by
  change Holds (Box.lit 33 / Box.lit 1000) _
  exact (Holds.num 33).div (Holds.num 1000)

theorem broad_facts {R D L : Box} {r d l : ℝ}
    (hr : Holds R r) (hd : Holds D d) (hl : Holds L l) (hb : broad R D L = true) :
    0 < l ∧ (0 < d →
      (0 < r*d ∧ r*d < 1/2-d ∧ r*d+(1/2-d) < 1/2 ∧
        r*d ≤ 151/1000 ∧ z (r*d,1/2-d) < 33/1000) ∧
      0 < deriv (fun t => kernel t (r*d,1/2-d)) l ∧
      Holds (QBox R D L) (boundaryBeta (r*d,1/2-d) l / d)) := by
  simp only [broad, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := hb
  have hrl := hr.positive h₁
  have hru := hr.lt Holds.one h₂
  have hg := ((Holds.one.div Holds.two).sub hd)
  have hab := (hr.mul hd).lt hg h₃
  refine ⟨hl.positive h₆, fun hp => ?_⟩
  have hsum : r*d+(1/2-d) < 1/2 := by
    have hlt := mul_lt_mul_of_pos_right hru hp
    linarith only [hlt]
  have hHl := hold_Hl hr hd hl
  have hQ := (((hold_Gl hr hd hl).neg.mul (hg.sub (hr.mul hd))).div (hl.mul hHl))
  refine ⟨⟨mul_pos hrl hp,hab,hsum,(hr.mul hd).le aCap h₄,
    ((hr.mul hd).mul hg).lt productCap h₅⟩,?_,?_⟩
  · rw [(der_kernel r d l hab.ne).deriv]
    exact div_pos (mul_pos hp (hHl.positive h₇)) (sub_pos.mpr hab)
  · rw [beta_identity r d l hp.ne' hab.ne, mul_div_cancel_left₀ _ hp.ne']
    exact hQ

end Eval
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
