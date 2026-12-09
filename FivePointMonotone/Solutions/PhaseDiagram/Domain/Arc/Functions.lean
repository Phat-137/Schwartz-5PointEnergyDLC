import FivePointMonotone.Solutions.PhaseDiagram.Domain.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The two implicit equations away from the diagonal

H is the numerator of the divided kernel. G is the energy gap from the
endpoint. We work with partial derivatives in physical coordinates.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open FivePointMonotone.PhaseDiagram.Domain FivePointMonotone.Foundation
noncomputable section

def H (a b l : ℝ) := h l a - h l b
def G (a b l : ℝ) := gap l (a,b)

def Ha (a _b l : ℝ) := -k l a
def Hb (_a b l : ℝ) := k l b
def hL (x l : ℝ) :=
  x^2*((2-4*x^2)*gaussian l (2*x^2-1) - gaussian l (-x))
def Hl (a b l : ℝ) := hL a l - hL b l

def Ga (a b l : ℝ) :=
  2*l*(-gaussian l (-a) + 2*b*gaussian l (a*b) + 2*a*gaussian l (2*a^2-1))
def Gb (a b l : ℝ) := Ga b a l
def Gl (a b l : ℝ) :=
  -2*a*gaussian l (-a) - 2*b*gaussian l (-b) + 4*a*b*gaussian l (a*b) +
    (2*a^2-1)*gaussian l (2*a^2-1) + (2*b^2-1)*gaussian l (2*b^2-1) +
    (3/2)*gaussian l (-(1/2)) + gaussian l (-1)

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
