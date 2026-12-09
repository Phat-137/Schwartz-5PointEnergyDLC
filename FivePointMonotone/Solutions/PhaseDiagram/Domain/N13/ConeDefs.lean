import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.RadialCover

/-!
# Coefficients of a polynomial minorant for the competitor's energy gap

The coordinates are u = a + b − 2s and v = (s − a)(b − s).
The radial equation cancels the linear term in u. A nonnegative multiple
of the diagonal kernel times v can then be discarded.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N13
noncomputable section

def ca (s l : ℝ) :=
  l^2*Real.exp (l * -s) + Real.exp (l*(2*s^2-1))*(2*l+8*l^2*s^2)

def cb (s l : ℝ) :=
  Real.exp (l * -s)*l^3/3 - Real.exp (l*(2*s^2-1))*(8*l^2*s+32*l^3*s^3/3)

def cc (s l : ℝ) := Real.exp (l * -s)*l^4/12

def ce (s l : ℝ) := Real.exp (l * -s)*l^5/60

def cd (s l : ℝ) := 2*l^2*Real.exp (l*s^2)*(1-l*s^2/3)

def conePoly (s u v a b c e d : ℝ) :=
  a*u^2 - b*(u^3+3*u*v) + c*(u^4+4*u^2*v+2*v^2) -
    e*(u^5+5*u^3*v+5*u*v^2) + d*(v-s*u)^2

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N13
