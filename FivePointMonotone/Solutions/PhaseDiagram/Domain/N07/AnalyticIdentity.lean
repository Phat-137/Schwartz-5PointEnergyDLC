import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Analytic

/-! # Recovery of the physical kernel, energy, and multiplier -/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
open FivePointMonotone.PhaseDiagram.Domain
open FivePointMonotone.Foundation
noncomputable section

private theorem eval_sub (r d l : ℝ) (a b : Expr) :
    Expr.eval r d l (a-b) = Expr.eval r d l a - Expr.eval r d l b := rfl

private theorem exp_one (x : ℝ) : Real.exp x = 1 + x*expRemainder 1 x := by
  simpa only [expRemainder, Nat.factorial_zero, Nat.cast_one, div_one] using
    expRemainder_recurrence 0 x

private theorem exp_two (x : ℝ) : Real.exp x = 1+x+x^2*expRemainder 2 x := by
  have h₁ := exp_one x
  have h₂ := expRemainder_recurrence 1 x
  norm_num only [Nat.factorial_one, Nat.cast_one, div_one] at h₂
  rw [h₂] at h₁
  convert h₁ using 1 <;> ring

theorem H_identity (r d l : ℝ) :
    d * H r d l = h l (r*d) - h l (1/2-d) := by
  have he : Real.exp (l*(2*(1/2-d)^2-1)) =
      Real.exp (-l*(1/2-d)) * Real.exp (-l*d*(3-2*d)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold h gaussian
  rw [he, exp_one (-l*d*(3-2*d))]
  simp only [H,hExpr,eval_sub,Expr.eval]
  ring

private theorem endpoint_energy (l : ℝ) :
    energyAt l endpoint = 6 + 3*Real.exp (-l/2) + Real.exp (-l) := by
  norm_num [energyAt, familyEnergy, depthEnergy, endpoint, gaussian]
  ring

theorem G_identity (r d l : ℝ) :
    d^2 * G r d l = gap l (r*d,1/2-d) := by
  have eb : Real.exp (l*(-(1/2-d))) = Real.exp (-l/2)*Real.exp (l*d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have eA : Real.exp (l*(2*(r*d)^2-1)) =
      Real.exp (-l)*Real.exp ((2*l*r*r*d)*d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have eB : Real.exp (l*(2*(1/2-d)^2-1)) =
      Real.exp (-l/2)*Real.exp ((l*(-2+2*d))*d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have ea : l*(-(r*d)) = (-l*r)*d := by ring
  have ez : l*(r*d*(1/2-d)) = (l*r*(1/2-d))*d := by ring
  unfold gap
  rw [endpoint_energy]
  unfold energyAt familyEnergy depthEnergy gaussian
  dsimp only
  rw [eb,eA,eB,ea,ez]
  rw [exp_two ((-l*r)*d), exp_two (l*d), exp_two ((l*r*(1/2-d))*d),
    exp_two ((2*l*r*r*d)*d), exp_two ((l*(-2+2*d))*d)]
  simp only [G,gExpr,eval_sub,Expr.eval]
  ring

theorem kernel_identity (r d l : ℝ) (hab : r*d ≠ 1/2-d) :
    kernel l (r*d,1/2-d) = d*H r d l / (1/2-d-r*d) := by
  simp only [kernel, hab, ↓reduceIte]
  rw [← H_identity]

theorem root_of_zero {r d l : ℝ} (hl : 0 < l) (hab : r*d ≠ 1/2-d)
    (hH : H r d l = 0) (hG : G r d l = 0) :
    boundaryRoot (r*d,1/2-d) l := by
  refine ⟨hl, ?_, ?_⟩
  · rw [kernel_identity r d l hab,hH,mul_zero,zero_div]
  · rw [← G_identity,hG,mul_zero]

theorem der_kernel (r d l : ℝ) (hab : r*d ≠ 1/2-d) :
    HasDerivAt (fun t => kernel t (r*d,1/2-d))
      (d*Hl r d l / (1/2-d-r*d)) l := by
  convert ((der_Hl r d l).const_mul d).div_const (1/2-d-r*d) using 1
  funext t
  exact kernel_identity r d t hab

theorem der_gap (r d l : ℝ) :
    HasDerivAt (fun t => gap t (r*d,1/2-d)) (d^2*Gl r d l) l := by
  convert (der_Gl r d l).const_mul (d^2) using 1
  funext t
  exact (G_identity r d t).symm

theorem beta_identity (r d l : ℝ) (hd : d ≠ 0) (hab : r*d ≠ 1/2-d) :
    boundaryBeta (r*d,1/2-d) l =
      d * (-Gl r d l * (1/2-d-r*d) / (l*Hl r d l)) := by
  unfold boundaryBeta
  rw [(der_gap r d l).deriv, (der_kernel r d l hab).deriv]
  have hg : 1/2-d-r*d ≠ 0 := sub_ne_zero.mpr hab.symm
  by_cases hl : l = 0
  · simp [hl]
  by_cases hk : Hl r d l = 0
  · simp [hk]
  field_simp

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
