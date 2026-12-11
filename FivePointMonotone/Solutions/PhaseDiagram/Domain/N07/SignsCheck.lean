import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.SignsTail

/-!
# Rational interval checks for the endpoint signs

The evaluations mirror the regularized moment and kernel expressions.
Every arithmetic operation uses Fixed.Box and its validity flag. The
orders and the two unconstrained coefficient indices are explicit inputs.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
open FivePointMonotone.PhaseDiagram.Domain Fixed
set_option maxHeartbeats 2000000

namespace Bounds

def sec2 (U V : Box) : ℕ → Box
  | 0 => 0
  | n+1 => V * sec2 U V n + Box.lit n * U.pow (n-1)

def sec (U V : Box) (n : ℕ) : Box :=
  (List.range n).foldr (fun j s => U.pow (n-1-j)*V.pow j+s) 0

def lowerMom (R D : Box) (n : ℕ) : Box :=
  -4*Box.lit n*R + 2*R.pow 2*sec2 1 (1-R*D) n +
    4*R.pow 2*(1/2-D).pow 2*sec2 1 (1+R*D*(1/2-D)) n

def moment (R D : Box) (n : ℕ) : Box :=
  lowerMom R D n + 2*Box.lit n*(1/2:Box).pow (n-1) +
    2*sec2 (1/2) (1/2+D) n +
    (2-2*D).pow 2*sec2 (1/2) (2*(1/2-D).pow 2) n +
    (2:Box).pow n*R.pow (2*n)*D.pow (2*n-2)

def kernel (R D : Box) (n : ℕ) : Box :=
  let B := 1/2-D
  let A := R*D
  let U := 1-A
  let V := 1-B
  let AA := 2*A.pow 2
  let BB := 2*B.pow 2
  (R*U.pow (n-1)-2*R.pow 2*D*AA.pow (n-1)-
    (2*B*V.pow (n-1)+2*B.pow 2*(3-2*D)*sec V BB (n-1)))/(B-A)

def coefficient (R D Q : Box) (n : ℕ) : Box :=
  moment R D n + Q*Box.lit n*kernel R D n

def support (R D Q : Box) (n : ℕ) : Box :=
  lowerMom R D n - 3*Q*Box.lit n*Box.lit n*(1/2+D).pow (n-1)/(1/2-D-R*D)

def increase (R D : Box) : Box :=
  let B := 1/2-D
  let U := 1-R*D
  let Z := 1+R*D*B
  2*B*R*(1+B)*sec Z U 6-2*U.pow 6

end Bounds

noncomputable section

private lemma four : Holds 4 4 := by change Holds (Box.lit 4) _; simpa using Holds.num 4
private lemma three : Holds 3 3 := by change Holds (Box.lit 3) _; simpa using Holds.num 3
private lemma half : Holds (1/2:Box) (1/2:ℝ) := Holds.one.div Holds.two

lemma hold_sec2 {U V : Box} {u v : ℝ} (hu : Holds U u) (hv : Holds V v) (n : ℕ) :
    Holds (Bounds.sec2 U V n) (sec2 u v n) := by
  induction n with
  | zero => exact Holds.zero
  | succ n ih => exact (hv.mul ih).add ((Holds.num n).mul (hu.pow (n-1)))

lemma hold_sec {U V : Box} {u v : ℝ} (hu : Holds U u) (hv : Holds V v) (n : ℕ) :
    Holds (Bounds.sec U V n) (powerSum n u v) := by
  have hs (L : List ℕ) :
      Holds (L.foldr (fun j s => U.pow (n-1-j)*V.pow j+s) 0)
        ((L.map fun j => u^(n-1-j)*v^j).sum) := by
    induction L with
    | nil => exact Holds.zero
    | cons j js ih => exact ((hu.pow _).mul (hv.pow _)).add ih
  simpa only [Bounds.sec, powerSum, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range] using hs (List.range n)

lemma hold_lowerMom {R D : Box} {r d : ℝ} (hr : Holds R r) (hd : Holds D d) (n : ℕ) :
    Holds (Bounds.lowerMom R D n) (lower_mom r d n) := by
  exact (((four.neg.mul (Holds.num n)).mul hr).add
    ((Holds.two.mul (hr.pow 2)).mul (hold_sec2 Holds.one (Holds.one.sub (hr.mul hd)) n))).add
      ((((four.mul (hr.pow 2)).mul ((half.sub hd).pow 2))).mul
        (hold_sec2 Holds.one (Holds.one.add ((hr.mul hd).mul (half.sub hd))) n))

lemma hold_moment {R D : Box} {r d : ℝ} (hr : Holds R r) (hd : Holds D d) (n : ℕ) :
    Holds (Bounds.moment R D n) (scaled_mom r d n) := by
  have h₀ := (hold_lowerMom hr hd n).add
    ((Holds.two.mul (Holds.num n)).mul (half.pow (n-1)))
  have h₁ := h₀.add (Holds.two.mul (hold_sec2 half (half.add hd) n))
  have h₂ := h₁.add (((Holds.two.sub (Holds.two.mul hd)).pow 2).mul
    (hold_sec2 half (Holds.two.mul ((half.sub hd).pow 2)) n))
  exact h₂.add (((Holds.two.pow n).mul (hr.pow (2*n))).mul (hd.pow (2*n-2)))

lemma hold_kernel {R D : Box} {r d : ℝ} (hr : Holds R r) (hd : Holds D d) (n : ℕ) :
    Holds (Bounds.kernel R D n) (scaled_k r d n) := by
  have hb := half.sub hd
  have ha := hr.mul hd
  have hu := Holds.one.sub ha
  have hv := Holds.one.sub hb
  have hA := Holds.two.mul (ha.pow 2)
  have hB := Holds.two.mul (hb.pow 2)
  exact (((hr.mul (hu.pow (n-1))).sub
    ((((Holds.two.mul (hr.pow 2)).mul hd)).mul (hA.pow (n-1)))).sub
    (((Holds.two.mul hb).mul (hv.pow (n-1))).add
      ((((Holds.two.mul (hb.pow 2)).mul (three.sub (Holds.two.mul hd)))).mul
        (hold_sec hv hB (n-1))))).div (hb.sub ha)

lemma hold_coefficient {R D Q : Box} {r d q : ℝ}
    (hr : Holds R r) (hd : Holds D d) (hq : Holds Q q) (n : ℕ) :
    Holds (Bounds.coefficient R D Q n) (scaled_mom r d n+q*n*scaled_k r d n) :=
  (hold_moment hr hd n).add ((hq.mul (Holds.num n)).mul (hold_kernel hr hd n))

lemma coefficient_scaled {r d q : ℝ} {n : ℕ} (hab : r*d < 1/2-d) (hn : 1 ≤ n) :
    coeff n (r*d,1/2-d) (q*d) = d^2*(scaled_mom r d n+q*n*scaled_k r d n) := by
  rw [coeff,scaled_mom_identity r d n hn,kernel_scaled hab hn]
  ring

lemma hold_support {R D Q : Box} {r d q : ℝ}
    (hr : Holds R r) (hd : Holds D d) (hq : Holds Q q) (n : ℕ) :
    Holds (Bounds.support R D Q n)
      (lower_mom r d n - 3*q*n*n*(1/2+d)^(n-1)/(1/2-d-r*d)) :=
  (hold_lowerMom hr hd n).sub
    (((((three.mul hq).mul (Holds.num n)).mul (Holds.num n)).mul
      ((half.add hd).pow (n-1))).div ((half.sub hd).sub (hr.mul hd)))

lemma hold_increase {R D : Box} {r d : ℝ} (hr : Holds R r) (hd : Holds D d) :
    Holds (Bounds.increase R D)
      (2*(1/2-d)*r*(1+(1/2-d))*powerSum 6 (1+r*d*(1/2-d)) (1-r*d)-2*(1-r*d)^6) :=
  (((((Holds.two.mul (half.sub hd)).mul hr).mul (Holds.one.add (half.sub hd))).mul
    (hold_sec (Holds.one.add ((hr.mul hd).mul (half.sub hd))) (Holds.one.sub (hr.mul hd)) 6))).sub
      (Holds.two.mul ((Holds.one.sub (hr.mul hd)).pow 6))

end

/-- The two boundary indices may have either sign. -/
def headCheck (R D Q : Box) (first last n : ℕ) : Bool :=
  if n = first ∨ n = last then true
  else if first < n ∧ n < last then (Bounds.coefficient R D Q n).neg
  else (Bounds.coefficient R D Q n).pos

def localCheck (R D Q : Box) (cutoff first last : ℕ) : Bool :=
  decide (2 ≤ cutoff ∧ cutoff ≤ 48 ∧ 1 ≤ first ∧ first ≤ last ∧ last < cutoff) &&
  R.pos && Q.pos && (R+Q).lt 1 && (R*D).lt (1/2-D) &&
  ((List.range (cutoff-2)).all fun i => headCheck R D Q first last (i+2)) &&
  (Bounds.support R D Q cutoff).pos &&
  ((1/2+D)*(Box.lit cutoff+1)).le (Box.lit cutoff)

def momentCheck (R D Q : Box) (cutoff : ℕ) : Bool :=
  let Z := R+Q/2
  decide (7 ≤ cutoff ∧ cutoff ≤ 48) && Z.pos && (Z*D).lt (1/2-D) &&
  (Bounds.lowerMom Z D cutoff).pos && (Bounds.increase Z D).pos &&
  ((List.range (cutoff-7)).all fun i => (Bounds.moment Z D (i+7)).pos)

end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
