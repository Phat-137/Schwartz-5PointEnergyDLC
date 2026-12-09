import FivePointMonotone.Solutions.PhaseDiagram.Domain.N13.Series
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.RadialRoot

/-!
# A separable expansion at the radial square

The equality of energies permits adding any multiple of the energy difference
to its exponent derivative. We expand the atom
  (l (t + s) - c) exp(l t)
and group the two terms depending on a single depth before bounding them.
Two choices of c give the lower and upper bounds for the same derivative.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N13
open FivePointMonotone.PhaseDiagram.Domain FivePointMonotone.Foundation N12
noncomputable section

def Z (s l : ℝ) := Real.exp (l*(s^2-1))
def D (s l : ℝ) := 2*l*s*((s+s^2)+(s+2*s^2-1)*Z s l)
def H (s l : ℝ) := D s l / (1-4*s)
def Q (s l c : ℝ) := 1+l*s*(1+s)-c
def Y (s l c : ℝ) := l*(2*s^2-1)+l*s-c

/-- Second divided difference for the terms involving one depth. -/
def A (s l c t : ℝ) :=
  4*(l*s)*(1+Z s l)*quad (-c) 1 (l*(s-t)) +
    Z s l*(2*(1+Y s l c)+4*l*(t+s)^2*quad (Y s l c) 1 (2*l*(t^2-s^2)))

def B (s l c d : ℝ) := quad (Q s l c-1) 1 (-l*d)

def slope (l : ℝ) (p : Param) := familyEnergy (fun t => t * gaussian l t) p

private def atom (s l c t : ℝ) := (l*(t+s)-c) * gaussian l t
private def part (s l c t : ℝ) := 2*atom s l c (-t) + atom s l c (2*t^2-1)

private theorem shift (s l : ℝ) :
    gaussian l (2*s^2-1) = gaussian l (s^2)*Z s l := by
  unfold gaussian Z
  rw [← Real.exp_add]
  congr 1
  ring

private theorem radial_eq {s l : ℝ} (h : radial s l = 0) :
    gaussian l (-s) = 2*s*gaussian l (s^2)*(1+Z s l) := by
  rw [radial, shift] at h
  linarith only [h]

theorem radialD_eq {s l : ℝ} (h : radial s l = 0) :
    -l*radialD s l = gaussian l (s^2)*D s l := by
  rw [radialD, radial_eq h, shift]
  unfold D
  ring

private lemma atom_eq (s l c t r a u : ℝ) (ha : l*(r+s)-c = a) (hu : l*(t-r) = u) :
    atom s l c t - atom s l c r =
      gaussian l r * ((a+1)*u + quad a 1 u*u^2) := by
  have he : gaussian l t = gaussian l r * Real.exp u := by
    unfold gaussian
    rw [← Real.exp_add, ← hu]
    congr 1
    ring
  have ha' : l*(t+s)-c = a+1*u := by rw [← ha, ← hu]; ring
  unfold atom
  rw [he,ha,ha']
  linear_combination gaussian l r * quad_eq a 1 u

private lemma part_eq {s l : ℝ} (hr : radial s l = 0) (c t : ℝ) :
    part s l c t - part s l c s = l * gaussian l (s^2) *
      ((2*D s l - 4*s*Q s l c)*(t-s) + A s l c t*(t-s)^2) := by
  have h₁ := atom_eq s l c (-t) (-s) (-c) (l*(s-t)) (by ring) (by ring)
  have h₂ := atom_eq s l c (2*t^2-1) (2*s^2-1) (Y s l c) (2*l*(t^2-s^2))
    (by unfold Y; ring) (by ring)
  rw [radial_eq hr] at h₁
  rw [shift] at h₂
  unfold part A
  have e : 2*D s l - 4*s*Q s l c =
      -4*s*(1+Z s l)*(1-c) + 4*s*Z s l*(1+Y s l c) := by
    unfold D Q Y
    ring
  rw [e]
  linear_combination 2 * h₁ + h₂

private lemma prod_eq (s l c z : ℝ) :
    4*(atom s l c z - atom s l c (s^2)) = l*gaussian l (s^2) *
      (4*Q s l c*(z-s^2) + 4*l*B s l c (s^2-z)*(s^2-z)^2) := by
  have h := atom_eq s l c z (s^2) (Q s l c-1) (-l*(s^2-z))
    (by unfold Q; ring) (by ring)
  unfold B
  linear_combination 4 * h

private lemma atom_energy (s l c : ℝ) (p : Param) :
    part s l c p.1 + part s l c p.2 + 4*atom s l c (z p) =
      l*slope l p + (l*s-c)*energyAt l p := by
  unfold part atom slope energyAt familyEnergy depthEnergy z
  ring

theorem slope_eq {s l : ℝ} {p : Param} (hl : 0 < l) (hr : radial s l = 0)
    (he : diagonalGap l s p = 0) (c : ℝ) :
    slope l p - slope l (square s) = gaussian l (s^2) *
      (2*D s l*(p.1+p.2-2*s) + A s l c p.1*(s-p.1)^2 + A s l c p.2*(p.2-s)^2 -
        4*Q s l c*(s-p.1)*(p.2-s) + 4*l*B s l c (s^2-z p)*(s^2-z p)^2) := by
  have h := atom_energy s l c (square s)
  simp only [square, z, ← sq] at h
  have hsq : part s l c s + part s l c s + 4*atom s l c (s^2) =
      l*slope l (square s) + (l*s-c)*energyAt l (square s) := h
  have hp := atom_energy s l c p
  rw [show energyAt l p = energyAt l (square s) from sub_eq_zero.mp he] at hp
  have hz : z p - s^2 = s*(p.1+p.2-2*s)-(s-p.1)*(p.2-s) := by unfold z; ring
  have hprod := prod_eq s l c (z p)
  rw [hz] at hprod
  apply mul_left_cancel₀ hl.ne'
  linear_combination hsq - hp + part_eq hr c p.1 + part_eq hr c p.2 + hprod

/-- Second divided difference for the negative of the energy at exponent -1. -/
def M (s t : ℝ) :=
  -2*Real.exp s*quad 1 0 (t-s) +
    Real.exp (1-2*s^2)*(2-4*(t+s)^2*quad 1 0 (-2*(t^2-s^2)))

private lemma exp_inc (r x : ℝ) :
    Real.exp (r+x) - Real.exp r = Real.exp r * (x + quad 1 0 x*x^2) := by
  rw [Real.exp_add]
  linear_combination Real.exp r * quad_eq 1 0 x

private def negPart (t : ℝ) := -2*Real.exp t - Real.exp (1-2*t^2)

private lemma negPart_eq (s t : ℝ) :
    negPart t - negPart s = (-2*Real.exp s + 4*s*Real.exp (1-2*s^2))*(t-s) +
      M s t*(t-s)^2 := by
  have h₁ := exp_inc s (t-s)
  have h₂ := exp_inc (1-2*s^2) (-2*(t^2-s^2))
  rw [add_sub_cancel] at h₁
  rw [show 1-2*s^2 + -2*(t^2-s^2) = 1-2*t^2 by ring] at h₂
  unfold negPart M
  linear_combination -2 * h₁ - h₂

private lemma negEnergy (p : Param) :
    -energyAt (-1) p = negPart p.1 + negPart p.2 - 4*Real.exp (-z p) := by
  simp only [energyAt, familyEnergy, depthEnergy, gaussian, negPart, z, neg_one_mul, neg_neg,
    neg_sub]
  ring

theorem minus_eq (s : ℝ) (p : Param) :
    -diagonalGap (-1) s p = -2*radial s (-1)*(p.1+p.2-2*s) +
      M s p.1*(s-p.1)^2 + M s p.2*(p.2-s)^2 -
      4*Real.exp (-(s^2))*((s-p.1)*(p.2-s) + quad 1 0 (s^2-z p)*(s^2-z p)^2) := by
  rw [diagonalGap, neg_sub, ← neg_sub_neg (energyAt (-1) p) (energyAt (-1) (square s)),
    negEnergy, negEnergy]
  have h := exp_inc (-(s^2)) (s^2-z p)
  rw [show -(s^2)+(s^2-z p) = -(z p) by ring] at h
  simp only [square, z, ← sq, radial, gaussian, neg_one_mul, neg_neg, neg_sub] at h ⊢
  linear_combination negPart_eq s p.1 + negPart_eq s p.2 - 4 * h

private lemma gauss_deriv (l t : ℝ) :
    HasDerivAt (fun x => gaussian x t) (t*gaussian l t) l := by
  unfold gaussian
  convert ((hasDerivAt_id' l).mul_const t).exp using 1
  ring

private lemma energy_deriv (l : ℝ) (p : Param) :
    HasDerivAt (fun x => energyAt x p) (slope l p) l :=
  (((((gauss_deriv l (-p.1)).const_mul 2).add ((gauss_deriv l (-p.2)).const_mul 2)).add
    ((gauss_deriv l (p.1*p.2)).const_mul 4)).add (gauss_deriv l (2*p.1^2-1))).add
      (gauss_deriv l (2*p.2^2-1))

theorem derivative_eq (s l : ℝ) (p : Param) :
    deriv (fun x => -diagonalGap x s p) l = -(slope l p - slope l (square s)) :=
  ((energy_deriv l p).sub (energy_deriv l (square s))).neg.deriv

theorem at_zero (s : ℝ) (p : Param) :
    normalizedDifference s p 0 =
      (2-8*s)*(p.1+p.2-2*s) - 2*(p.1+p.2-2*s)^2 := by
  rw [normalizedDifference, ite_eq_left rfl, derivative_eq]
  simp only [slope, familyEnergy, depthEnergy, square, gaussian, zero_mul, Real.exp_zero]
  ring

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N13
