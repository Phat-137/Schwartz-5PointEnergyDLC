import FivePointMonotone.Solutions.PhaseDiagram.Domain.N10.Cover
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N10.Delta
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N10.Identity

/-!
# PD-N10. Nesting of the deletion sets

Put l = L(s), u = ls, k = 1/l, V = -L'(s)/l². For m = (a+b)/2 use
t = l(m-s), z = l²(s²-ab), r = l(b-a)/2. Then r² = z + 2ut + t².
A competitor of nonpositive gap has t > 0. In these coordinates
j = z + t² is positive, and the desired implication follows from

  2u F - (j/l) F_s > 0.

The soft critical equation cancels the linear terms of this combination.
After multiplication by exp(u+t)/4, the three contributions have polynomial
lower bounds on two depth intervals. The Bernstein expansions in Polynomial
prove strict positivity throughout the rectangles, including the small
neighborhood handled separately in PD-N09.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain
open FivePointMonotone.PhaseDiagram.Domain Set
noncomputable section

namespace N10
open N09

private lemma chart {s l : ℝ} (hl : 0 < l) (p : Param) :
    Chart s l p (s*l) (1/l) (l*(mean p-s)) (l^2*(s^2-z p)) (l*(p.2-p.1)/2)
      (1/l*Real.exp (s*l*(1+s))) (Real.exp (s*l-l*(1-2*s^2))/2) (l*(1-2*s^2)) := by
  refine ⟨?_, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp
  · unfold z mean; ring
  · ring
  · field_simp
  · ring
  · unfold mean; ring
  · unfold mean; ring
  · unfold z; field_simp; ring
  · unfold center spread mean; field_simp; ring
  · unfold center spread mean; field_simp; ring
  · rw [show s*l+1/l*(s*l)^2 = s*l*(1+s) by field_simp]
    field_simp
  · ring

private lemma ranges {s l : ℝ} {p : Param} {b : Tile}
    (hs : s ∈ Icc (143/1000) (158/1000)) (hl : 0 < l)
    (hu : s*l ∈ Icc (99/100) 1) (hp : triangle p) (hz : z p < s^2)
    (ht : 1/4+s^2-s ≤ b.tm*s) :
    l*(mean p-s) ≤ b.tm ∧ l^2*(s^2-z p) ∈ Icc (0:ℝ) 1 := by
  have h₀ : 0 ≤ z p := mul_nonneg hp.1 (hp.1.trans hp.2.1)
  have hm : mean p ≤ 1/4+s^2 := by
    have h := mul_nonneg (sub_nonneg.mpr (hp.2.1.trans hp.2.2)) (sub_nonneg.mpr hp.2.2)
    unfold mean
    unfold z at hz
    linarith only [h,hz]
  have hs₀ : 0 < s := by linarith only [hs.1]
  have hb : 0 ≤ b.tm := by
    apply nonneg_of_mul_nonneg_left _ hs₀
    linarith only [ht, sq_nonneg (s-1/2)]
  refine ⟨?_, mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hz.le), ?_⟩
  · have h := mul_le_mul_of_nonneg_left ((sub_le_sub_right hm s).trans ht) hl.le
    linarith only [h,mul_le_mul_of_nonneg_left hu.2 hb]
  · have hu' : (s*l)^2 ≤ 1 := pow_le_one₀ (by positivity) hu.2
    linarith only [hu',mul_nonneg (sq_nonneg l) h₀]

private lemma change_range {s l x a X : ℝ} (hs : s ∈ Icc (143/1000) (158/1000))
    (hl : 0 < l) (hu : s*l ∈ Icc (99/100) 1) (ha : a ∈ Icc (0:ℝ) (1/2))
    (hx : l*(2*a^2-1) = -(l*(1-2*s^2))+x)
    (hX : l*(1-2*s^2)-1/(2*(1/l)) ≤ X) : x ∈ Icc (-(1/2)) X := by
  have hs₀ : 0 < s := by linarith only [hs.1]
  rw [show 1/(2*(1/l)) = l/2 by field_simp] at hX
  constructor
  · linarith only [hx,hs.2,mul_le_mul_of_nonneg_left hu.2 hs₀.le,
      mul_nonneg hl.le (sq_nonneg a)]
  · have ha' := pow_le_pow_left₀ ha.1 ha.2 2
    linarith only [hx,hX,mul_le_mul_of_nonneg_left ha' hl.le]

private lemma criterion {s l t d r u k' V ρ C q : ℝ} {p : Param} {b : Tile}
    (hc : Chart s l p u k' t d r ρ C q) (hk : k l s = 0)
    (h : Parameters b u k' V ρ C q) (ht : 0 < t) (ht' : t ≤ b.tm)
    (hz : d ∈ Icc (0:ℝ) 1)
    (hx : center u k' t r-spread u k' t r ∈ Icc (-(1/2)) b.X)
    (hy : center u k' t r+spread u k' t r ∈ Icc (-(1/2)) b.X)
    (hf : diagonalGap l s p ≤ 0) :
    0 < V*l*(moment l p - moment l (square s)) - 4*radial s l := by
  have h₁ := lower_A h ht ht' hz.1 hc.rr
  have h₂ := lower_B h ht ht' hz
  have h₃ := lower_C h ht ht' hz.1 hc.rr hx hy
  have hpos := (lower_pos h.tile ht ht' hz.1 hz.2).trans_le
    (add_le_add (add_le_add h₁ h₂) h₃)
  rw [identity hc hk] at hpos
  have hu : 0 < u := by linarith only [h.U.1]
  have hj : 0 ≤ j t d := add_nonneg hz.1 (sq_nonneg _)
  apply pos_of_mul_pos_right _ hj
  linarith only [pos_of_mul_pos_right hpos (by positivity),
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*u by positivity) hf]

lemma nesting {s l v : ℝ} {p : Param} (hs : s ∈ Icc (143/1000) (158/1000))
    (hu : s*l ∈ Icc (99/100) 1) (hl : 0 < l) (hk : k l s = 0)
    (hv : v = slope s (s*l)) (hp : triangle p) (hz : z p < s^2)
    (hm : 0 < mean p-s) (hf : diagonalGap l s p ≤ 0) :
    -v*(moment l p-moment l (square s))+4*l*radial s l < 0 := by
  subst v
  obtain ⟨b,hb,hbound⟩ := cover hs hu
  obtain ⟨ht',hz'⟩ := ranges hs hl hu hp hz hbound
  have hc := chart (s := s) hl p
  have hx := change_range hs hl hu ⟨hp.1,hp.2.1.trans hp.2.2⟩ hc.c₁ hb.X
  have hy := change_range hs hl hu ⟨hp.1.trans hp.2.1,hp.2.2⟩ hc.c₂ hb.X
  have h := criterion hc hk hb (mul_pos hl hm) ht' hz' hx hy hf
  convert mul_neg_of_neg_of_pos (neg_lt_zero.mpr hl) h using 1
  field_simp
  ring

end N10

theorem n10 : n10Spec := by
  intro t m s₀ l₀ L ht hs₀ hL s hst p hp _ hz _ hf
  have hs : s ∈ Icc (143/1000) (158/1000) := by
    constructor <;> linarith only [ht.1.1, hs₀.1.2, hst.1, hst.2]
  have hs' : s < 158/1000 := by linarith only [hs₀.1.2,hst.2]
  have hm := N10.delta_pos hs₀ hL ⟨hs.1,hst.2⟩ hp hz hf
  obtain ⟨hu,hd⟩ := N09.profile_deriv hL hs hs'
  obtain ⟨hl,hk,_⟩ := hL.2 s ⟨by linarith only [hs.1],hs.2⟩
  rw [N10.derivative hd]
  exact N10.nesting hs hu hl hk rfl hp hz hm hf

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain
