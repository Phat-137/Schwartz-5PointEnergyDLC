import FivePointMonotone.Solutions.PhaseDiagram.Domain.N10.Derivative
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N10.Top

/-!
# Cancellation of the linear terms

Apply the energy functional once to the integrand
(2u + V j x) exp(u+t+x), where x already includes the factor l.
Subtracting the square and grouping the three contributions leaves
an explicit linear part. The soft critical equation makes this equal
to j exp(u+t) times the radial residual.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N10
open FivePointMonotone.PhaseDiagram.Domain Real
noncomputable section

structure Chart (s l : ℝ) (p : Param) (u k t z r ρ C q : ℝ) : Prop where
  sk : s = u*k
  kp : 0 < k
  rr : r^2 = z + (2*u+t)*t
  a₀ : l * -s = -u
  b₀ : l * (s*s) = k*u^2
  c₀ : l * (2*s^2-1) = -q
  a₁ : l * -p.1 = -u-t+r
  a₂ : l * -p.2 = -u-t-r
  b : l * (p.1*p.2) = k*u^2-k*z
  c₁ : l * (2*p.1^2-1) = -q+(center u k t r-spread u k t r)
  c₂ : l * (2*p.2^2-1) = -q+(center u k t r+spread u k t r)
  mid : exp (u+k*u^2) = ρ/k
  top : exp (u-q) = 2*C

private def phi (u V t z x : ℝ) := (2*u+V*j t z*x)*(exp (u+t)*exp x)

private def test (u V t z l : ℝ) (p : Param) :=
  familyEnergy (fun x => phi u V t z (l*x)) p

private lemma test_value (u V t z l : ℝ) (p : Param) :
    test u V t z l p = exp (u+t) * (2*u*energyAt l p + V*j t z*l*moment l p) := by
  unfold test phi energyAt moment familyEnergy FivePointMonotone.Foundation.depthEnergy gaussian
  ring

private lemma test_A (u V t z r : ℝ) :
    (phi u V t z (-u-t+r)+phi u V t z (-u-t-r))/2 - phi u V t z (-u) =
      partA u V t z r + 2*u*exp t*(-t+r^2/2) := by
  have h (x : ℝ) : exp (u+t)*exp (-u-t+x) = exp x := by
    rw [← exp_add]; congr 1; ring
  unfold phi partA
  rw [sub_eq_add_neg (-u-t) r, h r, h (-r), ← exp_add, show u+t + -u = t by ring,
    Real.cosh_eq, Real.sinh_eq]
  ring

private lemma test_B {u k ρ : ℝ} (hk : 0 < k) (hw : exp (u+k*u^2) = ρ/k)
    (V t z : ℝ) :
    phi u V t z (k*u^2-k*z)-phi u V t z (k*u^2) =
      partB u k V ρ t z - 2*u*ρ*exp t*j t z := by
  have h : exp (u+t)*exp (k*u^2) = exp t*(ρ/k) := by
    rw [← hw, ← exp_add, ← exp_add]; congr 1; ring
  have h' : exp (u+t)*exp (k*u^2-k*z) = exp t*(ρ/k)*exp (-(k*z)) := by
    rw [sub_eq_add_neg, exp_add (k*u^2), ← mul_assoc, h]
  unfold phi partB
  rw [h',h]
  field_simp
  ring

private lemma test_C {u C q : ℝ} (hw : exp (u-q) = 2*C)
    (k V t z r : ℝ) :
    (phi u V t z (-q+(center u k t r-spread u k t r))+
      phi u V t z (-q+(center u k t r+spread u k t r)))/4 - phi u V t z (-q)/2 =
      partC u k V C q t z r + 2*u*C*exp t*linearTop u k t r := by
  have h : exp (u+t)*exp (-q) = exp t*(2*C) := by
    rw [← hw, ← exp_add, ← exp_add]; congr 1; ring
  have h' (x : ℝ) : exp (u+t)*exp (-q+x) = exp t*(2*C)*exp x := by
    rw [exp_add (-q), ← mul_assoc, h]
  unfold phi
  rw [h',h',h]
  dsimp only [partC,pairTop,diffTop]
  ring

variable {s l u k t z r ρ C q : ℝ} {p : Param}

private lemma linear_cancel (h : Chart s l p u k t z r ρ C q)
    (hc : FivePointMonotone.PhaseDiagram.Domain.k l s = 0) :
    2*u*exp t*(-t+r^2/2) - 2*u*ρ*exp t*j t z + 2*u*C*exp t*linearTop u k t r =
      j t z*exp (u+t)*radial s l := by
  have h₀ : exp u * exp (-u) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  have h₁ : exp u * exp (k*u^2) = ρ/k := by rw [← exp_add,h.mid]
  have h₂ : exp u * exp (-q) = 2*C := by rw [← exp_add,← sub_eq_add_neg,h.top]
  have he : u-1+8*s*(1+2*s*u)*C = 0 := by
    have hz := congrArg (fun x => exp u*x) hc
    simp only [FivePointMonotone.PhaseDiagram.Domain.k, gaussian,h.a₀,h.c₀] at hz
    have hls : l*s = u := by linarith only [h.a₀]
    rw [show 2*l*s^2 = 2*s*u by rw [← hls]; ring, hls] at hz
    linarith only [hz,congrArg (fun x => (u-1)*x) h₀,
      congrArg (fun x => 4*s*(1+2*s*u)*x) h₂]
  have hr : exp (u+t)*radial s l = exp t*(1-2*s*(ρ/k+2*C)) := by
    unfold radial gaussian
    rw [h.a₀,h.c₀,show l*s^2 = k*u^2 by rw [sq s,h.b₀],exp_add]
    linarith only [congrArg (fun x => exp t*x) h₀,
      congrArg (fun x => 2*s*exp t*x) h₁,congrArg (fun x => 2*s*exp t*x) h₂]
  rw [mul_assoc (j t z), hr, h.sk]
  rw [h.sk] at he
  have hk := h.kp
  unfold linearTop j
  rw [h.rr]
  field_simp
  linear_combination (z+(2*u+t)*t) * he

lemma identity (h : Chart s l p u k t z r ρ C q)
    (hc : FivePointMonotone.PhaseDiagram.Domain.k l s = 0) (V : ℝ) :
    partA u V t z r + partB u k V ρ t z + partC u k V C q t z r =
      exp (u+t)/4*(2*u*diagonalGap l s p +
        j t z*(V*l*(moment l p-moment l (square s))-4*radial s l)) := by
  have htest : (test u V t z l p - test u V t z l (square s))/4 =
      partA u V t z r + partB u k V ρ t z + partC u k V C q t z r +
        j t z*exp (u+t)*radial s l := by
    simp only [test,familyEnergy,FivePointMonotone.Foundation.depthEnergy,square,
      h.a₀,h.b₀,h.c₀,h.a₁,h.a₂,h.b,h.c₁,h.c₂]
    linarith only [test_A u V t z r, test_B h.kp h.mid V t z,
      test_C h.top k V t z r,linear_cancel h hc]
  rw [test_value,test_value] at htest
  unfold diagonalGap
  linarith only [htest]

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N10
