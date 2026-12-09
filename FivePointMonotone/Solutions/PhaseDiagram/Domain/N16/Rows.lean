import FivePointMonotone.Solutions.PhaseDiagram.Domain.N16.Edges

/-!
# The four edges and the integer area for each band

The two inner edges have strictly negative gap and the two outer ones
have positive gap, except where the left edge already lies on the axis.
The areas are stored as integers, in units of 1/(2·10¹⁴).
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N16

structure Row where
  band : Edge
  left : Edge
  innerLeft : Edge
  innerRight : Edge
  right : Edge

def Edge.below (u v : Edge) : Prop := u.start ≤ v.start ∧ u.stop ≤ v.stop

instance (u v : Edge) : Decidable (u.below v) := by unfold Edge.below; infer_instance

def Row.valid (r : Row) : Bool :=
  decide (3504050 ≤ r.band.start ∧ r.band.start < r.band.stop ∧ r.band.stop ≤ 5000000 ∧
    r.innerRight.start ≤ 440000 ∧ r.innerRight.stop ≤ 440000) &&
  decide (r.left.below r.innerLeft ∧ r.innerLeft.below r.innerRight ∧
    r.innerRight.below r.right) &&
  (decide (r.left.start = 0 ∧ r.left.stop = 0) || (r.left.test r.band).pos) &&
  (r.innerLeft.test r.band).neg && (r.innerRight.test r.band).neg && (r.right.test r.band).pos

def weight (v u w : Edge) : ℕ :=
  (v.stop-v.start)*((w.start-u.start)+(w.stop-u.stop))

def Row.lower (r : Row) := weight r.band r.innerLeft r.innerRight
def Row.upper (r : Row) := weight r.band r.left r.right

def chain : ℕ → List Row → Bool
  | i, [] => decide (i = 5000000)
  | i, r :: rs => decide (i = r.band.start) && chain r.band.stop rs

def total (f : Row → ℕ) : List Row → ℕ
  | [] => 0
  | r :: rs => f r + total f rs

end FivePointMonotone.Solutions.PhaseDiagram.Domain.N16
