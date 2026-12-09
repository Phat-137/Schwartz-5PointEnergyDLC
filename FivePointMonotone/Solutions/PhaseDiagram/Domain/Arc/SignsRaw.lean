import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.SignsBase

/-!
# Integer bounds for the finite sign tests

Scale each depth by S and each base of a power by S². The nth
coefficient multiplied by (b-a) S (S²)^n can then be checked using
only integer additions, multiplications and powers, without rounding.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open Fixed FivePointMonotone.PhaseDiagram.Domain

structure Range where
  lo : ℤ
  hi : ℤ

namespace Range

def scale (X : Range) (n : ℤ) : Range := ⟨n*X.lo,n*X.hi⟩
def prod (X Y : Range) : Range := ⟨max 0 X.lo * max 0 Y.lo, X.hi*Y.hi⟩
def signed (X Y : Range) : Range :=
  ⟨min (X.lo*Y.lo) (X.lo*Y.hi), max (X.hi*Y.lo) (X.hi*Y.hi)⟩
def pw (X : Range) (n : ℕ) : Range := ⟨(max 0 X.lo)^n,X.hi^n⟩
instance : Add Range := ⟨fun a b => ⟨a.lo+b.lo, a.hi+b.hi⟩⟩
instance : Sub Range := ⟨fun a b => ⟨a.lo-b.hi, a.hi-b.lo⟩⟩
def lit (n : ℤ) : Range := ⟨n,n⟩
def ofBox (X : Box) : Range := ⟨X.lo,X.hi⟩
def Within (X : Range) (x : ℝ) := (X.lo : ℝ) ≤ x ∧ x ≤ X.hi

namespace Within

variable {X Y : Range} {x y : ℝ}

lemma lit (n : ℤ) : (Range.lit n).Within n := ⟨le_rfl, le_rfl⟩

lemma add (h : X.Within x) (k : Y.Within y) : (X+Y).Within (x+y) := by
  change (↑(X.lo+Y.lo) : ℝ) ≤ x+y ∧ x+y ≤ ↑(X.hi+Y.hi)
  rw [Int.cast_add, Int.cast_add]
  exact ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

lemma sub (h : X.Within x) (k : Y.Within y) : (X-Y).Within (x-y) := by
  change (↑(X.lo-Y.hi) : ℝ) ≤ x-y ∧ x-y ≤ ↑(X.hi-Y.lo)
  rw [Int.cast_sub, Int.cast_sub]
  exact ⟨sub_le_sub h.1 k.2, sub_le_sub h.2 k.1⟩

lemma scale (h : X.Within x) (n : ℤ) (hn : 0 ≤ n) :
    (X.scale n).Within (n*x) := by
  simp only [Within, Range.scale, Int.cast_mul]
  have hn' : (0:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨mul_le_mul_of_nonneg_left h.1 hn', mul_le_mul_of_nonneg_left h.2 hn'⟩

lemma prod (h : X.Within x) (k : Y.Within y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (X.prod Y).Within (x*y) := by
  simp only [Within, Range.prod, Int.cast_mul, Int.cast_max, Int.cast_zero]
  exact ⟨mul_le_mul (max_le hx h.1) (max_le hy k.1) (le_max_left _ _) hx,
    mul_le_mul h.2 k.2 hy (hx.trans h.2)⟩

lemma signed (h : X.Within x) (k : Y.Within y) (hy : 0 ≤ y) :
    (X.signed Y).Within (x*y) := by
  simp only [Within, Range.signed, Int.cast_min, Int.cast_max, Int.cast_mul]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right h.1 hy)
    rcases le_total 0 (X.lo:ℝ) with hp | hp
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left k.1 hp)
    · exact min_le_of_right_le (mul_le_mul_of_nonpos_left k.2 hp)
  · apply le_trans (mul_le_mul_of_nonneg_right h.2 hy)
    rcases le_total 0 (X.hi:ℝ) with hp | hp
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left k.2 hp)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left k.1 hp)

lemma pw (h : X.Within x) (hx : 0 ≤ x) (n : ℕ) : (X.pw n).Within (x^n) := by
  simp only [Within, Range.pw, Int.cast_pow, Int.cast_max, Int.cast_zero]
  exact ⟨pow_le_pow_left₀ (le_max_left _ _) (max_le hx h.1) n,
    pow_le_pow_left₀ hx h.2 n⟩

end Within
end Range

def scaledCoeff (X Y Q : Box) (n : ℕ) : Range :=
  let x := Range.ofBox X
  let y := Range.ofBox Y
  let q := Range.ofBox Q
  let u := (Range.lit S - x).scale S
  let v := (Range.lit S - y).scale S
  let z := Range.lit (S*S) + x.prod y
  let A := (x.pw 2).scale 2
  let B := (y.pw 2).scale 2
  let k := (x.scale S).prod (u.pw (n-1)) - (y.scale S).prod (v.pw (n-1)) - A.pw n + B.pw n
  let m := (u.pw n).scale 2 + (v.pw n).scale 2 + (z.pw n).scale 4 + A.pw n + B.pw n -
    Range.lit (6*(S*S)^n+3*(S*S/2)^n)
  m.signed (y-x) + (k.signed q).scale n

lemma scaledCoeff_bound {X Y Q : Box} {a b β : ℝ} (ha : Holds X a) (hb : Holds Y b)
    (hq : Holds Q β) (hX : X.ok = true) (hY : Y.ok = true) (hQ : Q.ok = true)
    (ha' : 0 < a) (hab : a < b) (hb' : b < 1/2) (hβ : 0 < β)
    (n : ℕ) (hn : 1 ≤ n) :
    (scaledCoeff X Y Q n).Within (coeff n (a,b) β * ((b-a)*S*((S:ℝ)^2)^n)) := by
  have hS := Holds.spos
  have hS' : 0 ≤ S := by decide
  have h0 := ha'.trans hab
  have hu0 : 0 < 1-a := by linarith
  have hv0 : 0 < 1-b := by linarith
  have hx : (Range.ofBox X).Within (a*S) := ha hX
  have hy : (Range.ofBox Y).Within (b*S) := hb hY
  have hh : (Range.ofBox Q).Within (β*S) := hq hQ
  have hu := ((Range.Within.lit S).sub hx).scale S hS'
  have hv := ((Range.Within.lit S).sub hy).scale S hS'
  have hz := (Range.Within.lit (S*S)).add (hx.prod hy (by positivity) (by positivity))
  have hA := (hx.pw (by positivity) 2).scale 2 (by decide)
  have hB := (hy.pw (by positivity) 2).scale 2 (by decide)
  rw [show (S:ℝ)*(S-a*S) = (1-a)*(S:ℝ)^2 by ring] at hu
  rw [show (S:ℝ)*(S-b*S) = (1-b)*(S:ℝ)^2 by ring] at hv
  rw [show (↑(S*S) : ℝ)+a*S*(b*S) = (1+a*b)*(S:ℝ)^2 by push_cast; ring] at hz
  rw [show (↑(2:ℤ) : ℝ)*(a*S)^2 = 2*a^2*(S:ℝ)^2 by push_cast; ring] at hA
  rw [show (↑(2:ℤ) : ℝ)*(b*S)^2 = 2*b^2*(S:ℝ)^2 by push_cast; ring] at hB
  have hk := ((((hx.scale S hS').prod (hu.pw (by positivity) (n-1))
    (by positivity) (by positivity)).sub ((hy.scale S hS').prod
    (hv.pw (by positivity) (n-1)) (by positivity) (by positivity))).sub
    (hA.pw (by positivity) n)).add (hB.pw (by positivity) n)
  have hm := (((((hu.pw (by positivity) n).scale 2 (by decide)).add
    ((hv.pw (by positivity) n).scale 2 (by decide))).add
    ((hz.pw (by positivity) n).scale 4 (by decide))).add (hA.pw (by positivity) n)).add
    (hB.pw (by positivity) n)
  have hE := Range.Within.lit (6*(S*S)^n+3*(S*S/2)^n)
  have heq : (↑(S*S/2) : ℝ) = (1/2)*(S:ℝ)^2 := by norm_num [S]
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, heq] at hE
  have hfin := ((hm.sub hE).signed (hy.sub hx)
      (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hab.le hS.le))).add
    ((hk.signed hh (by positivity)).scale n (by positivity))
  refine Eq.mp (congrArg (scaledCoeff X Y Q n).Within ?_) hfin
  rw [coeff, shiftedMoment, endpoint_eq _ hn, moment_eq, kernel_eq hab, kn]
  have hp : ((S:ℝ)^2)^n = ((S:ℝ)^2)^(n-1)*(S:ℝ)^2 := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, show (S:ℝ)*S = (S:ℝ)^2 by ring, mul_pow, hp]
  have hd := (sub_pos.mpr hab).ne'
  field_simp

end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
