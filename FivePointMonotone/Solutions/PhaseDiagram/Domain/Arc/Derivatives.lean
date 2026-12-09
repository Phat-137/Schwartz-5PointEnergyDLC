import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Functions
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Partial derivatives and the boundary coefficient in physical coordinates -/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open FivePointMonotone.PhaseDiagram.Domain FivePointMonotone.Foundation
noncomputable section

private lemma h_depth (a l : ℝ) : HasDerivAt (h l) (-k l a) a := by
  have x := hasDerivAt_id' a
  have f := x.fun_mul (x.fun_neg.const_mul l).exp
  have g := ((x.fun_pow 2).const_mul 2).fun_mul
    ((((x.fun_pow 2).const_mul 2).sub_const 1).const_mul l).exp
  refine (f.fun_sub g).congr_deriv ?_
  unfold k gaussian
  norm_num
  ring

private lemma h_exponent (a l : ℝ) : HasDerivAt (fun t => h t a) (hL a l) l := by
  have f := (((hasDerivAt_id' l).mul_const (-a)).exp).const_mul a
  have g := (((hasDerivAt_id' l).mul_const (2*a^2-1)).exp).const_mul (2*a^2)
  refine (f.fun_sub g).congr_deriv ?_
  unfold hL gaussian
  ring

lemma der_Ha (a b l : ℝ) : HasDerivAt (fun x => H x b l) (Ha a b l) a :=
  (h_depth a l).sub_const _

lemma der_Hb (a b l : ℝ) : HasDerivAt (fun x => H a x l) (Hb a b l) b :=
  ((h_depth b l).const_sub _).congr_deriv (neg_neg _)

lemma der_Hl (a b l : ℝ) : HasDerivAt (H a b) (Hl a b l) l :=
  (h_exponent a l).fun_sub (h_exponent b l)

lemma der_Ga (a b l : ℝ) : HasDerivAt (fun x => G x b l) (Ga a b l) a := by
  have x := hasDerivAt_id' a
  have f := ((x.fun_neg.const_mul l).exp.const_mul 2).add_const (2*gaussian l (-b))
  have g := (((x.mul_const b).const_mul l).exp).const_mul 4
  have y := ((((x.fun_pow 2).const_mul 2).sub_const 1).const_mul l).exp
  refine ((((f.fun_add g).fun_add y).add_const
    (gaussian l (2*b^2-1))).sub_const (energyAt l endpoint)).congr_deriv ?_
  unfold Ga gaussian
  norm_num
  ring

lemma der_Gb (a b l : ℝ) : HasDerivAt (fun x => G a x l) (Gb a b l) b := by
  have he : (fun x => G a x l) = (fun x => G x a l) := by
    funext x
    simp only [G,gap,energyAt,familyEnergy,depthEnergy,mul_comm a x]
    ring
  rw [he]
  exact der_Ga b a l

private lemma energy_exp (a b l : ℝ) :
    HasDerivAt (fun t => energyAt t (a,b))
      (-2*a*gaussian l (-a) - 2*b*gaussian l (-b) + 4*a*b*gaussian l (a*b) +
       (2*a^2-1)*gaussian l (2*a^2-1) + (2*b^2-1)*gaussian l (2*b^2-1)) l := by
  have e (x : ℝ) := ((hasDerivAt_id' l).mul_const x).exp
  have f := ((e (-a)).const_mul 2).fun_add ((e (-b)).const_mul 2)
  have g := (f.fun_add ((e (a*b)).const_mul 4)).fun_add (e (2*a^2-1))
  refine (g.fun_add (e (2*b^2-1))).congr_deriv ?_
  unfold gaussian
  ring

lemma der_Gl (a b l : ℝ) : HasDerivAt (G a b) (Gl a b l) l := by
  refine ((energy_exp a b l).fun_sub (energy_exp 0 (1/2) l)).congr_deriv ?_
  unfold Gl
  norm_num
  ring

theorem kernel_deriv {a b l : ℝ} (hab : a < b) :
    deriv (fun t => kernel t (a,b)) l = Hl a b l / (b-a) := by
  simp only [kernel, ite_eq_right hab.ne]
  exact ((der_Hl a b l).div_const _).deriv

theorem beta_eq {a b l : ℝ} (hab : a < b) :
    boundaryBeta (a,b) l = -Gl a b l * (b-a) / (l * Hl a b l) := by
  change -(deriv (G a b) l) / (l * deriv (fun t => kernel t (a,b)) l) = _
  rw [(der_Gl a b l).deriv, kernel_deriv hab, ← mul_div_assoc, div_div_eq_mul_div]

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
