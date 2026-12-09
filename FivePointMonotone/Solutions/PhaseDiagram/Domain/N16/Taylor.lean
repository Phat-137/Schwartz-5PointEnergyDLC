import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# One-dimensional Taylor comparison and convex sections

We use Taylor's formula on the straight segment joining the centre of a
box to the point under consideration. For each fixed second coordinate
the negative sublevel set is an interval.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N16
open FivePointMonotone.PhaseDiagram.Domain Set
noncomputable section

private theorem taylor_aux {f g h : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x) :
    ∃ t ∈ Ioo (0:ℝ) 1, 2*f 1 = 2*f 0 + 2*g 0 + h t := by
  let D := f 1 - f 0 - g 0
  let F := fun t => f t - g 0*t - D*t^2
  let G := fun t => g t - g 0 - 2*D*t
  have dF (x : ℝ) : HasDerivAt F (G x) x :=
    (((hf x).sub ((hasDerivAt_id' x).const_mul (g 0))).sub
      ((hasDerivAt_pow 2 x).const_mul D)).congr_deriv (by dsimp [G]; norm_num; ring)
  have dG (x : ℝ) : HasDerivAt G (h x - 2*D) x :=
    (((hg x).sub_const (g 0)).sub ((hasDerivAt_id' x).const_mul (2*D))).congr_deriv (by ring)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_zero (f := F) (f' := G) zero_lt_one
    (fun t _ => (dF t).continuousAt.continuousWithinAt)
    (by dsimp [F,D]; ring) (fun t _ => dF t)
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_zero (f := G) (f' := fun x => h x - 2*D) hu.1
    (fun x _ => (dG x).continuousAt.continuousWithinAt)
    (by rw [he]; simp [G]) (fun x _ => dG x)
  refine ⟨t,⟨ht.1,ht.2.trans hu.2⟩,?_⟩
  dsimp [D] at ht'
  linarith only [ht']

def grad (l a b : ℝ) :=
  -2*l*gaussian l (-a) + 4*a*l*gaussian l (2*a^2-1) + 4*b*l*gaussian l (a*b)

def pure (l a b : ℝ) :=
  2*l*l*gaussian l (-a) + 4*l*(1+4*l*a^2)*gaussian l (2*a^2-1) +
    4*b^2*l*l*gaussian l (a*b)

def mixed (l a b : ℝ) := 4*l*(1+l*a*b)*gaussian l (a*b)

variable {a b : ℝ → ℝ} {x y r : ℝ}

private lemma gauss_deriv (l : ℝ) (ha : HasDerivAt a x r) :
    HasDerivAt (fun t => gaussian l (a t)) (gaussian l (a r) * (l*x)) r :=
  (ha.const_mul l).exp

private lemma gap_deriv (s l : ℝ) (ha : HasDerivAt a x r) (hb : HasDerivAt b y r) :
    HasDerivAt (fun t => diagonalGap l s (a t,b t))
      (grad l (a r) (b r)*x + grad l (b r) (a r)*y) r := by
  have d₁ := (gauss_deriv l ha.neg).const_mul 2
  have d₂ := (gauss_deriv l hb.neg).const_mul 2
  have d₃ := (gauss_deriv l (ha.fun_mul hb)).const_mul 4
  have d₄ := gauss_deriv l (((ha.pow 2).const_mul 2).sub_const 1)
  have d₅ := gauss_deriv l (((hb.pow 2).const_mul 2).sub_const 1)
  refine (((((d₁.add d₂).add d₃).add d₄).add d₅).sub_const
    (energyAt l (square s))).congr_deriv ?_
  unfold grad
  simp only [Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [mul_comm (b r) (a r)]
  ring

private lemma grad_deriv (l : ℝ) (ha : HasDerivAt a x r) (hb : HasDerivAt b y r) :
    HasDerivAt (fun t => grad l (a t) (b t))
      (pure l (a r) (b r)*x + mixed l (a r) (b r)*y) r := by
  have d₁ := (gauss_deriv l ha.neg).const_mul (-2*l)
  have d₂ := ((ha.const_mul 4).mul_const l).mul
    (gauss_deriv l (((ha.pow 2).const_mul 2).sub_const 1))
  have d₃ := ((hb.const_mul 4).mul_const l).mul (gauss_deriv l (ha.fun_mul hb))
  refine ((d₁.add d₂).add d₃).congr_deriv ?_
  unfold pure mixed
  simp only [Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

def quad (f u v A B C x y : ℝ) :=
  2*f + 2*(u*x+v*y) + (A*x^2 + 2*B*x*y + C*y^2)

theorem taylor (s l a b x y : ℝ) :
    ∃ r ∈ Ioo (0:ℝ) 1,
      2*diagonalGap l s (a+x,b+y) = quad (diagonalGap l s (a,b)) (grad l a b) (grad l b a)
        (pure l (a+r*x) (b+r*y)) (mixed l (a+r*x) (b+r*y))
        (pure l (b+r*y) (a+r*x)) x y := by
  let X := fun r : ℝ => a+r*x
  let Y := fun r : ℝ => b+r*y
  have hx (r : ℝ) : HasDerivAt X x r :=
    (((hasDerivAt_id' r).mul_const x).const_add a).congr_deriv (one_mul _)
  have hy (r : ℝ) : HasDerivAt Y y r :=
    (((hasDerivAt_id' r).mul_const y).const_add b).congr_deriv (one_mul _)
  let H := fun r => pure l (X r) (Y r)*x^2 + 2*mixed l (X r) (Y r)*x*y +
    pure l (Y r) (X r)*y^2
  have dg (r : ℝ) : HasDerivAt
      (fun t => grad l (X t) (Y t)*x + grad l (Y t) (X t)*y) (H r) r := by
    refine (((grad_deriv l (hx r) (hy r)).mul_const x).add
      ((grad_deriv l (hy r) (hx r)).mul_const y)).congr_deriv ?_
    unfold H mixed
    rw [mul_comm (Y r) (X r)]
    ring
  simpa only [X,Y,H,zero_mul,add_zero,one_mul,quad] using
    taylor_aux (fun r => gap_deriv s l (hx r) (hy r)) dg

lemma quad_pos {f u v A B C x y : ℝ} (ha : 0 < A)
    (h : 0 < 2*f-u^2/A + 2*(v-u*B/A)*y + (C-B^2/A)*y^2) :
    0 < quad f u v A B C x y := by
  have eq : quad f u v A B C x y =
      2*f-u^2/A + 2*(v-u*B/A)*y + (C-B^2/A)*y^2 + (A*x+u+B*y)^2/A := by
    unfold quad
    field_simp
    ring
  rw [eq]
  exact add_pos_of_pos_of_nonneg h (by positivity)

/-- The convexity inequality is needed only along the first coordinate. -/
lemma between {s l x y a b : ℝ} (hl : 0 < l) (hx : 0 ≤ x)
    (hx' : diagonalGap l s (x,b) < 0) (hy' : diagonalGap l s (y,b) < 0)
    (ha : a ∈ Icc x y) : diagonalGap l s (a,b) < 0 := by
  have h : ConvexOn ℝ (Ici 0) (fun z => energyAt l (z,b)) := by
    refine ⟨convex_Ici _,?_⟩
    intro z hz w hw c d hc hd he
    have convex (X Y : ℝ) := convexOn_exp.2 (mem_univ X) (mem_univ Y) hc hd he
    have hm := convex (l * -z) (l * -w)
    have hp := convex (l * (z*b)) (l * (w*b))
    have hq := convex (l * (2*z^2-1)) (l * (2*w^2-1))
    have hs := (convexOn_pow 2).2 hz hw hc hd he
    simp only [smul_eq_mul] at hm hp hq hs ⊢
    rw [show c*(l * -z)+d*(l * -w) = l * -(c*z+d*w) by ring] at hm
    rw [show c*(l * (z*b))+d*(l * (w*b)) = l * ((c*z+d*w)*b) by ring] at hp
    have hr : l*(2*(c*z+d*w)^2-1) ≤ c*(l*(2*z^2-1))+d*(l*(2*w^2-1)) := by
      linarith only [mul_le_mul_of_nonneg_left hs hl.le,congrArg (fun t => t*l) he]
    have hq' := (Real.exp_le_exp.mpr hr).trans hq
    dsimp [energyAt,familyEnergy,FivePointMonotone.Foundation.depthEnergy,gaussian]
    linarith only [hm,hp,hq',congrArg (fun t => t*Real.exp (l * -b)) he,
      congrArg (fun t => t*Real.exp (l * (2*b^2-1))) he]
  have h₁ : x ∈ Ici (0:ℝ) ∧ energyAt l (x,b) < energyAt l (square s) :=
    ⟨hx,sub_neg.mp hx'⟩
  have h₂ : y ∈ Ici (0:ℝ) ∧ energyAt l (y,b) < energyAt l (square s) :=
    ⟨hx.trans (ha.1.trans ha.2),sub_neg.mp hy'⟩
  exact sub_neg.mpr (((h.convex_lt (energyAt l (square s))).ordConnected.out h₁ h₂ ha).2)

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N16
