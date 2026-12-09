import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.Calculus

/-!
# Second-order comparison for the equal-energy tests

A multiple of the zero energy gap can be added to any of the desired signs.
The resulting single pair potential is a linear polynomial times the Gaussian
plus a multiple of a shifted power. We also allow a multiple of ab - 0.015
to prove the upper bound on the product.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N14
open FivePointMonotone.PhaseDiagram.Domain Set

structure Weights (α : Type) where
  l : α
  t : α
  u : α
  v : α
  q : α

noncomputable section
variable (n : ℕ) (P : Weights ℝ)

def φ (x : ℝ) := (P.t + P.u*x) * gaussian P.l x + P.v*(1+x)^n

def dφ (x : ℝ) :=
  (P.l*(P.t + P.u*x) + P.u) * gaussian P.l x + P.v*n*(1+x)^(n-1)

def ddφ (x : ℝ) :=
  P.l*(P.l*(P.t + P.u*x) + 2*P.u) * gaussian P.l x +
    P.v*n*((n-1:ℕ):ℝ)*(1+x)^(n-2)

def test (s a b : ℝ) :=
  familyEnergy (φ n P) (a,b) - familyEnergy (φ n P) (square s) + P.q*(a*b - 15/1000)

def grad (a b : ℝ) :=
  -2*dφ n P (-a) + 4*a*dφ n P (2*a^2-1) + 4*b*dφ n P (a*b) + P.q*b

def pure (a b : ℝ) :=
  2*ddφ n P (-a) + 4*dφ n P (2*a^2-1) + 16*a^2*ddφ n P (2*a^2-1) +
    4*b^2*ddφ n P (a*b)

def mixed (a b : ℝ) := 4*dφ n P (a*b) + 4*a*b*ddφ n P (a*b) + P.q

private lemma φ_deriv (x : ℝ) : HasDerivAt (φ n P) (dφ n P x) x := by
  have h := hasDerivAt_id' x
  exact ((((h.const_mul P.u).const_add P.t).fun_mul (h.const_mul P.l).exp).fun_add
    (((h.const_add 1).pow n).const_mul P.v)).congr_deriv (by unfold dφ gaussian; ring)

private lemma dφ_deriv (x : ℝ) : HasDerivAt (dφ n P) (ddφ n P x) x := by
  have h := hasDerivAt_id' x
  have d := (((h.const_mul P.u).const_add P.t).const_mul P.l).add_const P.u
  refine ((d.fun_mul (h.const_mul P.l).exp).fun_add
    (((h.const_add 1).pow (n-1)).const_mul (P.v*n))).congr_deriv ?_
  unfold ddφ gaussian
  rw [show n-2 = n-1-1 by omega]
  ring

variable {a b : ℝ → ℝ} {x y r : ℝ}

private lemma test_deriv (s : ℝ) (ha : HasDerivAt a x r) (hb : HasDerivAt b y r) :
    HasDerivAt (fun t => test n P s (a t) (b t))
      (grad n P (a r) (b r)*x + grad n P (b r) (a r)*y) r := by
  have d₁ := ((φ_deriv n P _).comp r ha.neg).const_mul 2
  have d₂ := ((φ_deriv n P _).comp r hb.neg).const_mul 2
  have d₃ := ((φ_deriv n P _).comp r (ha.fun_mul hb)).const_mul 4
  have d₄ := (φ_deriv n P _).comp r (((ha.pow 2).const_mul 2).sub_const 1)
  have d₅ := (φ_deriv n P _).comp r (((hb.pow 2).const_mul 2).sub_const 1)
  refine ((((((d₁.add d₂).add d₃).add d₄).add d₅).sub_const
    (familyEnergy (φ n P) (square s))).add
    (((ha.fun_mul hb).sub_const (15/1000)).const_mul P.q)).congr_deriv ?_
  unfold grad
  simp only [Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [mul_comm (b r) (a r)]
  ring

private lemma grad_deriv (ha : HasDerivAt a x r) (hb : HasDerivAt b y r) :
    HasDerivAt (fun t => grad n P (a t) (b t))
      (pure n P (a r) (b r)*x + mixed n P (a r) (b r)*y) r := by
  have d₁ := ((dφ_deriv n P _).comp r ha.neg).const_mul (-2)
  have d₂ := (ha.const_mul 4).mul
    ((dφ_deriv n P _).comp r (((ha.pow 2).const_mul 2).sub_const 1))
  have d₃ := (hb.const_mul 4).mul ((dφ_deriv n P _).comp r (ha.fun_mul hb))
  refine (((d₁.add d₂).add d₃).add (hb.const_mul P.q)).congr_deriv ?_
  unfold pure mixed
  simp only [Function.comp_apply, Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  ring

/-- Twice the Taylor polynomial with the Hessian evaluated along the segment. -/
def quad (f u v A B C x y : ℝ) :=
  2*f + 2*u*x + 2*v*y + A*x^2 + 2*B*x*y + C*y^2

lemma compare_test (s a b x y : ℝ)
    (h : ∀ r ∈ Ioo (0:ℝ) 1,
      0 < quad (test n P s a b) (grad n P a b) (grad n P b a)
        (pure n P (a+r*x) (b+r*y)) (mixed n P (a+r*x) (b+r*y))
        (pure n P (b+r*y) (a+r*x)) x y) :
    0 < test n P s (a+x) (b+y) := by
  let X := fun r : ℝ => a+r*x
  let Y := fun r : ℝ => b+r*y
  have hx (r : ℝ) : HasDerivAt X x r :=
    (((hasDerivAt_id' r).mul_const x).const_add a).congr_deriv (one_mul _)
  have hy (r : ℝ) : HasDerivAt Y y r :=
    (((hasDerivAt_id' r).mul_const y).const_add b).congr_deriv (one_mul _)
  let H := fun r => pure n P (X r) (Y r)*x^2 + 2*mixed n P (X r) (Y r)*x*y +
    pure n P (Y r) (X r)*y^2
  have dg (r : ℝ) : HasDerivAt
      (fun t => grad n P (X t) (Y t)*x + grad n P (Y t) (X t)*y) (H r) r := by
    refine (((grad_deriv n P (hx r) (hy r)).mul_const x).add
      ((grad_deriv n P (hy r) (hx r)).mul_const y)).congr_deriv ?_
    unfold H mixed
    rw [mul_comm (Y r) (X r)]
    ring
  let R := -2*(test n P s a b + grad n P a b*x + grad n P b a*y)
  have gt (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : R < H r := by
    dsimp only [R,H,X,Y]
    have e := h r hr
    unfold quad at e
    linarith only [e]
  have e := N09.second_comparison (fun r _ => test_deriv n P s (hx r) (hy r))
    (fun r _ => dg r) gt
  simp only [X,Y, R, zero_mul, add_zero, one_mul] at e
  linarith only [e]

/-- Eliminate the first displacement by completing the square. -/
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

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N14
