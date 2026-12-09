import FivePointMonotone.TaskStatements.PhaseDiagram.Domain

/-!
# Fixed precision bounds for the phase diagram

The integer endpoints have a common decimal denominator. Division and
exponentiation check their own domains. Every comparison includes the
validity flags of both arguments, including any intermediate operations.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Fixed

def S : ℤ := 100000000000000000000000000

structure Box where
  lo : ℤ
  hi : ℤ
  ok : Bool := true
  deriving Repr

namespace Box

def lit (n : ℕ) : Box := ⟨n*S, n*S, true⟩
instance (n : ℕ) : OfNat Box n := ⟨lit n⟩
instance : Add Box := ⟨fun a b => ⟨a.lo+b.lo, a.hi+b.hi, a.ok && b.ok⟩⟩
instance : Neg Box := ⟨fun a => ⟨-a.hi, -a.lo, a.ok⟩⟩
instance : Sub Box := ⟨fun a b => a + -b⟩

def lower (a b : Box) : ℤ :=
  min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))

def upper (a b : Box) : ℤ :=
  max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))

instance : Mul Box := ⟨fun a b =>
  ⟨lower a b / S, upper a b / S + 1, a.ok && b.ok⟩⟩

def recipPos (a : Box) : Box :=
  ⟨S^2 / a.hi, S^2 / a.lo + 1, a.ok && decide (0 < a.lo)⟩

def reciprocal (a : Box) : Box :=
  if 0 < a.lo then a.recipPos else -(-a).recipPos

instance : Div Box := ⟨fun a b => a * b.reciprocal⟩

def pow (a : Box) : ℕ → Box
  | 0 => 1
  | n+1 => pow a n * a

def lt (a b : Box) : Bool := a.ok && b.ok && decide (a.hi < b.lo)
def le (a b : Box) : Bool := a.ok && b.ok && decide (a.hi ≤ b.lo)
def pos (a : Box) : Bool := a.ok && decide (0 < a.lo)
def neg (a : Box) : Bool := a.ok && decide (a.hi < 0)

end Box

/-- The implication keeps out-of-domain inputs from entailing a bound. -/
def Holds (a : Box) (x : ℝ) : Prop := a.ok = true → (a.lo:ℝ) ≤ x * S ∧ x * S ≤ a.hi

namespace Holds
variable {a b : Box} {x y : ℝ}

theorem spos : (0:ℝ) < S := by norm_num [S]

theorem num (n : ℕ) : Holds (Box.lit n) (n:ℝ) := by
  intro _
  simp [Box.lit]

theorem zero : Holds 0 0 := by change Holds (Box.lit 0) _; simpa using num 0
theorem one : Holds 1 1 := by change Holds (Box.lit 1) _; simpa using num 1
theorem two : Holds 2 2 := by change Holds (Box.lit 2) _; simpa using num 2

theorem input {l u : ℝ} (lo hi : ℤ) (h : x ∈ Set.Icc l u)
    (hl : (lo:ℝ) ≤ l*S) (hu : u*S ≤ (hi:ℝ)) : Holds ⟨lo,hi,true⟩ x :=
  fun _ => ⟨hl.trans (mul_le_mul_of_nonneg_right h.1 spos.le),
    (mul_le_mul_of_nonneg_right h.2 spos.le).trans hu⟩

theorem add (ha : Holds a x) (hb : Holds b y) : Holds (a+b) (x+y) := by
  intro h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from h)
  change (↑(a.lo+b.lo):ℝ) ≤ (x+y)*S ∧ (x+y)*S ≤ ↑(a.hi+b.hi)
  rw [add_mul, Int.cast_add, Int.cast_add]
  exact ⟨add_le_add (ha h₁).1 (hb h₂).1, add_le_add (ha h₁).2 (hb h₂).2⟩

theorem neg (ha : Holds a x) : Holds (-a) (-x) := by
  intro h
  change (↑(-a.hi):ℝ) ≤ -x*S ∧ -x*S ≤ ↑(-a.lo)
  rw [neg_mul, Int.cast_neg, Int.cast_neg]
  exact ⟨neg_le_neg (ha h).2, neg_le_neg (ha h).1⟩

theorem sub (ha : Holds a x) (hb : Holds b y) : Holds (a-b) (x-y) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg


private lemma corners {l u a b c : ℝ} (h : a ≤ x ∧ x ≤ b)
    (ha : l ≤ a*c ∧ a*c ≤ u) (hb : l ≤ b*c ∧ b*c ≤ u) :
    l ≤ x*c ∧ x*c ≤ u := by
  rcases le_total 0 c with hc | hc
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right h.1 hc),
      (mul_le_mul_of_nonneg_right h.2 hc).trans hb.2⟩
  exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right h.2 hc),
    (mul_le_mul_of_nonpos_right h.1 hc).trans ha.2⟩

private lemma roundDown (n d : ℤ) (hd : 0 < d) :
    (↑(n/d) : ℝ) * d ≤ n := by
  rw [mul_comm]
  exact_mod_cast Int.mul_ediv_self_le (x := n) hd.ne'

private lemma roundUp (n d : ℤ) (hd : 0 < d) :
    (n:ℝ) ≤ (↑(n/d + 1) : ℝ) * d := by
  rw [Int.cast_add, Int.cast_one]
  exact_mod_cast (Int.lt_ediv_add_one_mul_self n hd).le

theorem mul (ha : Holds a x) (hb : Holds b y) : Holds (a*b) (x*y) := by
  intro h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from h)
  have hh : (Box.lower a b:ℝ) ≤ (x*S)*(y*S) ∧ (x*S)*(y*S) ≤ Box.upper a b := by
    refine corners (ha h₁) ?_ ?_ <;> rw [mul_comm _ (y*S)] <;>
      refine corners (hb h₂) ?_ ?_ <;> rw [mul_comm] <;>
      unfold Box.lower Box.upper <;>
      simp only [Int.cast_min, Int.cast_max, Int.cast_mul, min_le_iff, le_max_iff, le_refl,
        true_or, or_true, and_self]
  rw [mul_mul_mul_comm, ← mul_assoc] at hh
  exact ⟨le_of_mul_le_mul_right ((roundDown _ S (by decide)).trans hh.1) spos,
    le_of_mul_le_mul_right (hh.2.trans (roundUp _ S (by decide))) spos⟩

theorem pow (ha : Holds a x) (n : ℕ) : Holds (a.pow n) (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem lt (ha : Holds a x) (hb : Holds b y) (h : a.lt b = true) : x < y := by
  simp only [Box.lt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact lt_of_mul_lt_mul_right ((ha h.1.1).2.trans_lt
    ((Int.cast_lt.mpr h.2).trans_le (hb h.1.2).1)) spos.le

theorem le (ha : Holds a x) (hb : Holds b y) (h : a.le b = true) : x ≤ y := by
  simp only [Box.le, Bool.and_eq_true, decide_eq_true_eq] at h
  exact le_of_mul_le_mul_right ((ha h.1.1).2.trans
    ((Int.cast_le.mpr h.2).trans (hb h.1.2).1)) spos

theorem positive (ha : Holds a x) (h : a.pos = true) : 0 < x := by
  simp only [Box.pos, Bool.and_eq_true, decide_eq_true_eq] at h
  exact pos_of_mul_pos_left ((Int.cast_pos.mpr h.2).trans_le (ha h.1).1) spos.le

theorem negative (ha : Holds a x) (h : a.neg = true) : x < 0 := by
  simp only [Box.neg, Bool.and_eq_true, decide_eq_true_eq] at h
  exact neg_of_mul_neg_left ((ha h.1).2.trans_lt (Int.cast_lt_zero.mpr h.2)) spos.le


private theorem recipPos (ha : Holds a x) : Holds a.recipPos x⁻¹ := by
  intro h
  obtain ⟨ho,hlo⟩ := Bool.and_eq_true_iff.mp
    (show (a.ok && decide (0 < a.lo)) = true from h)
  have hl := of_decide_eq_true hlo
  have h₁ : (0:ℝ) < a.lo := Int.cast_pos.mpr hl
  have hx := ha ho
  have h₂ := h₁.trans_le hx.1
  have hh : 0 < a.hi := Int.cast_pos.mp (h₂.trans_le hx.2)
  have hv : x⁻¹*S = (↑(S^2):ℝ)/(x*S) := by
    have hs : (S:ℝ) ≠ 0 := spos.ne'
    rw [Int.cast_pow, div_mul_eq_div_div, div_right_comm]
    field_simp
  change (↑(S^2 / a.hi : ℤ):ℝ) ≤ x⁻¹*S ∧ x⁻¹*S ≤ (↑(S^2 / a.lo + 1 : ℤ):ℝ)
  rw [hv]
  have hpos : (0:ℝ) ≤ ↑(S^2 : ℤ) := by rw [Int.cast_pow]; exact sq_nonneg _
  exact ⟨((le_div_iff₀ (h₂.trans_le hx.2)).mpr (roundDown _ _ hh)).trans
    (div_le_div_of_nonneg_left hpos h₂ hx.2),
    (div_le_div_of_nonneg_left hpos h₁ hx.1).trans ((div_le_iff₀ h₁).mpr (roundUp _ _ hl))⟩

theorem reciprocal (ha : Holds a x) : Holds a.reciprocal x⁻¹ := by
  unfold Box.reciprocal
  split
  · exact ha.recipPos
  · simpa only [inv_neg, neg_neg] using ha.neg.recipPos.neg

theorem div (ha : Holds a x) (hb : Holds b y) : Holds (a/b) (x/y) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb.reciprocal

end Holds

namespace Box

def sum (f : ℕ → Box) : ℕ → Box
  | 0 => 0
  | n+1 => sum f n + f n

def taylor (a : Box) := sum (fun i => a.pow i / lit i.factorial) 25

def smallExp (a : Box) : Box :=
  let b := a.taylor
  ⟨b.lo-20, b.hi+20, b.ok && a.ok && decide (-S ≤ a.lo ∧ a.hi ≤ S)⟩

def exp (a : Box) : Box := ((a / 32).smallExp).pow 32

end Box

namespace Holds
variable {a : Box} {x : ℝ}

theorem sum {f : ℕ → Box} {g : ℕ → ℝ} (n : ℕ) (h : ∀ i < n, Holds (f i) (g i)) :
    Holds (Box.sum f n) (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => rw [Finset.sum_range_zero]; exact zero
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (ih fun i hi => h i (by omega)).add (h n (by omega))

theorem smallExp (ha : Holds a x) : Holds a.smallExp (Real.exp x) := by
  intro h
  change ((a.taylor.ok && a.ok) && decide (-S ≤ a.lo ∧ a.hi ≤ S)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have he := ha h.1.2
  have h₁ : -(S:ℝ) ≤ a.lo := by exact_mod_cast h.2.1
  have h₂ : (a.hi:ℝ) ≤ S := by exact_mod_cast h.2.2
  have hx : |x| ≤ 1 := by
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_right _ spos
    · rw [neg_one_mul]; exact h₁.trans he.1
    · rw [one_mul]; exact he.2.trans h₂
  let p := ∑ i ∈ Finset.range 25, x^i / i.factorial
  have ht : Holds a.taylor p := sum _ (fun i _ => (ha.pow i).div (num _))
  have herr : |Real.exp x - p| * S ≤ 20 := by
    refine (mul_le_mul_of_nonneg_right (Real.exp_bound hx (n := 25) (by decide)) spos.le).trans ?_
    have hp : |x|^25 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    norm_num [Nat.factorial, S]
    linarith only [hp]
  rw [← abs_of_pos spos, ← abs_mul, sub_mul, abs_le] at herr
  obtain ⟨hL,hU⟩ := ht h.1.1
  change (↑(a.taylor.lo-20):ℝ) ≤ Real.exp x*S ∧ Real.exp x*S ≤ (↑(a.taylor.hi+20):ℝ)
  push_cast
  constructor <;> linarith only [hL,hU,herr]

theorem exp (ha : Holds a x) : Holds a.exp (Real.exp x) := by
  have hc : Holds 32 32 := by change Holds (Box.lit 32) _; simpa using num 32
  have he := (ha.div hc).smallExp.pow 32
  rw [← Real.exp_nat_mul, show (↑(32:ℕ):ℝ) * (x / 32) = x by push_cast; ring] at he
  exact he

end Holds
end FivePointMonotone.Solutions.PhaseDiagram.Domain.Fixed
