import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Functions

/-!
# Local conditions for a certified root chart

Each partial derivative is allowed its own mean-value point. The residual
matrix and the changes of the two physical coordinates are estimated
together. The last condition transfers a zero at the right edge of a
chart to the uniqueness region of the following chart.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
noncomputable section

def Sample (a b l u d v : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (w : ℝ) : Prop :=
  ∃ x y z : ℝ, |x-a| ≤ u ∧ |y-b| ≤ d ∧ |z-l| ≤ v ∧ f x y z = w

structure Slopes (a b l u d v ha hb hl ga gb gl : ℝ) : Prop where
  ha' : Sample a b l u d v Ha ha
  hb' : Sample a b l u d v Hb hb
  hl' : Sample a b l u d v Hl hl
  ga' : Sample a b l u d v Ga ga
  gb' : Sample a b l u d v Gb gb
  gl' : Sample a b l u d v Gl gl

def stepA (a b l p q ha hb hl ga gb gl dx dy dz : ℝ) :=
  -(p*H a b l + q*G a b l) + (1-(p*ha+q*ga))*dx -
    (p*hb+q*gb)*dy - (p*hl+q*gl)*dz

def stepL (a b l r t ha hb hl ga gb gl dx dy dz : ℝ) :=
  -(r*H a b l + t*G a b l) - (r*ha+t*ga)*dx -
    (r*hb+t*gb)*dy + (1-(r*hl+t*gl))*dz

structure Valid (a b l u d v p q r t : ℝ) : Prop where
  up : 0 < u
  dp : 0 < d
  vp : 0 < v
  inv : p*t-q*r ≠ 0
  signs : ∀ ha hb hl ga gb gl, Slopes a b l u d v ha hb hl ga gb gl →
    0 < p*ha+q*ga ∧ ha*gl-hl*ga < 0 ∧ hb*ga-ha*gb < 0
  maps : ∀ ha hb hl ga gb gl, Slopes a b l u d v ha hb hl ga gb gl →
    ∀ dx dy dz : ℝ, |dx| ≤ u → |dy| ≤ d → |dz| ≤ v →
      |stepA a b l p q ha hb hl ga gb gl dx dy dz| ≤ u ∧
      |stepL a b l r t ha hb hl ga gb gl dx dy dz| ≤ v

def Transfer (a b l u d v p q r t a' l' u' v' : ℝ) : Prop :=
  ∀ ha hb hl ga gb gl, Slopes a b l u d v ha hb hl ga gb gl →
  ∀ dx dz : ℝ, |dx| ≤ u → |dz| ≤ v →
    |a+stepA a b l p q ha hb hl ga gb gl dx d dz-a'| ≤ u' ∧
    |l+stepL a b l r t ha hb hl ga gb gl dx d dz-l'| ≤ v'

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
