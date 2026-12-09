import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Envelope
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.PolyBounds
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Recurrence
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.SignsIdentity
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.SignsLocal

/-!
# The off-diagonal sign certificates

The exterior continuation fixes c = β₀+2a₀. This allows one common
polynomial test on two rectangles to control the derivative at every
order on both charts. Only the root enclosure and local sign checks
are repeated for each individual chart.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open FivePointMonotone.PhaseDiagram.Domain Fixed Set
noncomputable section

private lemma scaled_pos {k t u : ℝ} (h : k*t = u) (hk : 0 ≤ k) (hu : 0 < u) : 0 < t :=
  pos_of_mul_pos_right (h.symm ▸ hu) hk

private lemma initial {a b c : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : 1000*a+500*b-190 ∈ Icc (0:ℝ) 80)
    (hy : 1000*b-260 ∈ Icc (-80:ℝ) 90)
    (hw : 1000*c+1400*b-660 ∈ Icc (-8:ℝ) 12)
    (hx' : 1000*b-260 ≤ 60 ∨ 8 ≤ 1000*a+500*b-190) : Initial a b c :=
  ⟨scaled_pos (initial_eq0 a b c hab) (by norm_num) (poly0_pos hx hy hw hx'),
   scaled_pos (initial_eq1 a b c hab) (by norm_num) (poly1_pos hx hy hw hx'),
   scaled_pos (initial_eq2 a b c hab) (by norm_num) (poly2_pos hx hy hw hx'),
   scaled_pos (initial_eq3 a b c hab) (by norm_num) (poly3_pos hx hy hw hx'),
   scaled_pos (initial_eq4 a b c hab) (by norm_num) (poly4_pos hx hy hw hx'),
   scaled_pos (initial_eq5 a b c hab) (by norm_num) (poly5_pos hx hy hw hx'),
   scaled_pos (initial_eq6 a b c hab) (by norm_num)
     (mul_pos (by positivity) (poly6_pos hx hy hw hx')),
   scaled_pos (initial_eq7 a b c hab) (by norm_num)
     (mul_pos (by positivity) (poly7_pos hx hy hw hx'))⟩

theorem middleSigns_sound {a₀ b l : ℝ} {X Y Q : Box}
    (ha : Holds X a₀) (hb : Holds Y b) (hq : Holds Q (boundaryBeta (a₀,b) l))
    (hkl : 0 < deriv (fun x => kernel x (a₀,b)) l)
    (hc : middleSigns X Y Q = true) : LocalArcSigns (a₀,b) l ∧ ExteriorArcSigns (a₀,b) l := by
  obtain ⟨hloc,hext⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨localSigns_sound ha hb hq hkl hloc, ?_⟩
  have ha₀ : 0 < a₀ := by
    simp only [localSigns, Bool.and_eq_true] at hloc
    exact ha.positive hloc.1.1.1.1.1.1.1.1
  let β := boundaryBeta (a₀,b) l
  intro a haa _ hcap hz
  obtain ⟨hx,hy,hw,hx',hab,hb',hzero⟩ := envelope_sound ha hb hq hext haa hcap hz
  constructor
  · intro n hn _
    have ha' := ha₀.trans_le haa
    have hinit := initial (c := β+2*a₀) ha' hab hx hy hw hx'
    have hr := rates_positive ha' hab hb' hinit n hn
    change 0 < deriv (fun x => coeff n (x,b) (β-2*(x-a₀))) a
    rw [coeff_deriv hab a₀ β n hn, show β-2*(a-a₀) = β+2*a₀-2*a by ring]
    exact mul_pos (by exact_mod_cast (show 0 < n by omega)) hr
  · intro hneg n hn
    exact exterior_moment (hzero hneg).1 (hzero hneg).2 (hab.trans hb').le hb'.le n hn

theorem upperSigns_sound {a₀ b l : ℝ} {X Y Q : Box}
    (ha : Holds X a₀) (hb : Holds Y b) (hq : Holds Q (boundaryBeta (a₀,b) l))
    (hkl : 0 < deriv (fun x => kernel x (a₀,b)) l)
    (hc : upperSigns X Y Q = true) : LocalArcSigns (a₀,b) l ∧ ExteriorArcSigns (a₀,b) l :=
  middleSigns_sound ha hb hq hkl hc

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
