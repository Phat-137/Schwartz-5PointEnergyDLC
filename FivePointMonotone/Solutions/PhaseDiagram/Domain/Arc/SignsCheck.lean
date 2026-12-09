import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.SignsRaw

/-!
# Boolean tests for the two off-diagonal charts

The free tenth coefficient can only shorten or extend the negative
block. The last three local checks give the common tail from order 22.
The exterior coordinates are x = a + b/2 - 0.19, y = b - 0.26 and
w = β + 2a + 1.4b - 0.66. The last coordinate is constant when the
weight is continued with slope -2 in the first depth.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open Fixed

def signPoint (n : ℤ) : Box := ⟨n*10^20,n*10^20,true⟩

def headCheck (X Y Q : Box) (n : ℕ) : Bool :=
  let v := scaledCoeff X Y Q n
  if n = 10 then true else if 6 ≤ n ∧ n ≤ 9 then decide (v.hi < 0) else decide (0 < v.lo)

def localSigns (X Y Q : Box) : Bool :=
  let u := 1-X
  let v := 1-Y
  let z := 1+X*Y
  let h : Box := 1/2
  X.pos && X.lt Y && Y.lt h && Q.pos && (X+Y+Q).lt h &&
    ((List.range 20).all fun i => headCheck X Y Q (i+2)) &&
    (6+3*h.pow 22).lt (2*u.pow 22+4*z.pow 22) &&
    (u.pow 22).le (2*Y*z.pow 22) && (Y*v.pow 21).le (X*u.pow 21)

def envelope (X Y Q : Box) : Bool :=
  let c := Q+2*X
  let w := c+signPoint 1400000*Y
  let x := 2*X+Y
  (signPoint 180000).le Y && Y.le (signPoint 350000) &&
  (signPoint 380000).le x && (Y.le (signPoint 320000) || (signPoint 396000).le x) &&
  (signPoint 652000).le w && w.le (signPoint 672000) &&
  ((signPoint 287350).le c || (signPoint 66000).le (c*Y) ||
    ((signPoint 320000).le Y && (signPoint 160000).le c))

def middleSigns (X Y Q : Box) : Bool := localSigns X Y Q && envelope X Y Q
def upperSigns (X Y Q : Box) : Bool := middleSigns X Y Q

end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
