import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.SignsBase

/-!
# Successive weighted differences of the normalized derivative

The six factors remove all exponential terms except the one based
at 1+ab. Repeated factors remove the two terms with linear weights.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
noncomputable section

def step (r : ℝ) (f : ℕ → ℝ) (n : ℕ) := f (n+1) - r*f n

def d0 (a b c : ℝ) := rate a b (c-2*a)
def d1 (a b c : ℝ) := step (2*a^2) (d0 a b c)
def d2 (a b c : ℝ) := step (2*a^2) (d1 a b c)
def d3 (a b c : ℝ) := step (2*b^2) (d2 a b c)
def d4 (a b c : ℝ) := step (1-b) (d3 a b c)
def d5 (a b c : ℝ) := step (1-a) (d4 a b c)
def d6 (a b c : ℝ) := step (1-a) (d5 a b c)

def Initial (a b c : ℝ) : Prop :=
  0 < d0 a b c 2 ∧ 0 < d0 a b c 3 ∧ 0 < d1 a b c 3 ∧ 0 < d2 a b c 3 ∧
  0 < d3 a b c 3 ∧ 0 < d3 a b c 4 ∧ 0 < d4 a b c 4 ∧ 0 < d5 a b c 3

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
