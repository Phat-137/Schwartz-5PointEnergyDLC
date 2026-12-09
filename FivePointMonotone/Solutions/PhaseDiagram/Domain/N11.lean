import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.Analysis.Complex.ExponentialBounds

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone.PhaseDiagram.Domain
open Filter Set
open scoped Topology

namespace N11

set_option maxRecDepth 20000

/-!
Fixed-point integer interval arithmetic at scale `S = 10^24`, with validated
exponential bounds from `Real.exp_bound` on `x / 32` followed by five squarings.
-/

private def S : ℤ := 10 ^ 24

private lemma S_pos_int : (0 : ℤ) < S := by decide

private lemma S_pos : (0 : ℝ) < (S : ℝ) := by
  exact_mod_cast S_pos_int

private lemma S_ne_zero : (S : ℝ) ≠ 0 := ne_of_gt S_pos

private def flDiv (a d : ℤ) : ℤ := a / d

private def clDiv (a d : ℤ) : ℤ := -((-a) / d)

private def minZ (a b : ℤ) : ℤ := if a ≤ b then a else b

private def maxZ (a b : ℤ) : ℤ := if a ≤ b then b else a

private lemma minZ_eq (a b : ℤ) : minZ a b = min a b := (min_def a b).symm

private lemma maxZ_eq (a b : ℤ) : maxZ a b = max a b := (max_def a b).symm

private def intFact : ℕ → ℤ
  | 0 => 1
  | n + 1 => ((n : ℤ) + 1) * intFact n

private lemma intFact_eq (n : ℕ) : intFact n = (n.factorial : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [intFact, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma flDiv_mul_le (a : ℤ) {d : ℤ} (hd : 0 < d) :
    (flDiv a d : ℝ) * (d : ℝ) ≤ (a : ℝ) := by
  have hd0 : d ≠ 0 := ne_of_gt hd
  have hmod : 0 ≤ a % d := Int.emod_nonneg a hd0
  have hdiv : d * (a / d) + a % d = a := Int.mul_ediv_add_emod a d
  have hint : (a / d) * d ≤ a := by
    have : d * (a / d) ≤ a := by omega
    simpa [Int.mul_comm] using this
  exact_mod_cast hint

private lemma le_clDiv_mul (a : ℤ) {d : ℤ} (hd : 0 < d) :
    (a : ℝ) ≤ (clDiv a d : ℝ) * (d : ℝ) := by
  have h := flDiv_mul_le (-a) hd
  simp only [flDiv, clDiv, Int.cast_neg] at h ⊢
  linarith

private structure Box where
  lo : ℤ
  hi : ℤ

private def withStrictBox (b : Box) (f : Box → Box) : Box :=
  match b.lo, b.hi with
  | Int.ofNat lo, Int.ofNat hi => f ⟨Int.ofNat lo, Int.ofNat hi⟩
  | Int.ofNat lo, Int.negSucc hi => f ⟨Int.ofNat lo, Int.negSucc hi⟩
  | Int.negSucc lo, Int.ofNat hi => f ⟨Int.negSucc lo, Int.ofNat hi⟩
  | Int.negSucc lo, Int.negSucc hi => f ⟨Int.negSucc lo, Int.negSucc hi⟩

private lemma withStrictBox_eq (b : Box) (f : Box → Box) :
    withStrictBox b f = f b := by
  rcases b with ⟨lo, hi⟩
  cases lo <;> cases hi <;> rfl

private def Box.mem (b : Box) (x : ℝ) : Prop :=
  (b.lo : ℝ) ≤ x * (S : ℝ) ∧ x * (S : ℝ) ≤ (b.hi : ℝ)

private lemma Box.mem_lower {b : Box} {x : ℝ} (h : b.mem x) :
    (b.lo : ℝ) / (S : ℝ) ≤ x := by
  rw [div_le_iff₀ S_pos]
  exact h.1

private lemma Box.mem_upper {b : Box} {x : ℝ} (h : b.mem x) :
    x ≤ (b.hi : ℝ) / (S : ℝ) := by
  rw [le_div_iff₀ S_pos]
  exact h.2

private lemma Box.pos_of_lo {b : Box} {x : ℝ} (h : b.mem x) (hlo : 0 < b.lo) :
    0 < x := by
  have hloR : (0 : ℝ) < (b.lo : ℝ) := by exact_mod_cast hlo
  have hprod : 0 < x * (S : ℝ) := lt_of_lt_of_le hloR h.1
  by_contra hle
  have hx : x ≤ 0 := le_of_not_gt hle
  have : x * (S : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx (le_of_lt S_pos)
  linarith

private lemma Box.neg_of_hi {b : Box} {x : ℝ} (h : b.mem x) (hhi : b.hi < 0) :
    x < 0 := by
  have hhiR : (b.hi : ℝ) < 0 := by exact_mod_cast hhi
  have hprod : x * (S : ℝ) < 0 := lt_of_le_of_lt h.2 hhiR
  by_contra hge
  have hx : 0 ≤ x := le_of_not_gt hge
  have : 0 ≤ x * (S : ℝ) := mul_nonneg hx (le_of_lt S_pos)
  linarith

private def Box.ofRat (num den : ℤ) : Box :=
  ⟨flDiv (num * S) den, clDiv (num * S) den⟩

private lemma Box.mem_ofRat (num : ℤ) {den : ℤ} (hd : 0 < den) :
    (Box.ofRat num den).mem ((num : ℝ) / (den : ℝ)) := by
  have hdR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hd
  constructor
  · have h1 := flDiv_mul_le (num * S) hd
    rw [← le_div_iff₀ hdR] at h1
    simpa [Box.ofRat, mul_div_right_comm] using h1
  · have h2 := le_clDiv_mul (num * S) hd
    rw [← div_le_iff₀ hdR] at h2
    simpa [Box.ofRat, mul_div_right_comm] using h2

private lemma Box.mem_ofRat_eq (num den : ℤ) (x : ℝ)
    (hd : 0 < den := by decide) (hx : x = (num : ℝ) / (den : ℝ) := by norm_num) :
    (Box.ofRat num den).mem x := by
  rw [hx]
  exact Box.mem_ofRat num hd

private def Box.hull (u v : Box) : Box := ⟨minZ u.lo v.lo, maxZ u.hi v.hi⟩

private lemma Box.mem_hull_of_Icc {u v : Box} {a b x : ℝ}
    (hu : u.mem a) (hv : v.mem b) (hx : x ∈ Icc a b) :
    (Box.hull u v).mem x := by
  have hS : (0 : ℝ) ≤ (S : ℝ) := le_of_lt S_pos
  constructor
  · have hmin : ((minZ u.lo v.lo : ℤ) : ℝ) ≤ (u.lo : ℝ) := by
      rw [minZ_eq]
      exact_mod_cast min_le_left u.lo v.lo
    exact le_trans hmin (le_trans hu.1 (mul_le_mul_of_nonneg_right hx.1 hS))
  · have hmax : (v.hi : ℝ) ≤ ((maxZ u.hi v.hi : ℤ) : ℝ) := by
      rw [maxZ_eq]
      exact_mod_cast le_max_right u.hi v.hi
    exact le_trans (mul_le_mul_of_nonneg_right hx.2 hS) (le_trans hv.2 hmax)

private def Box.add (u v : Box) : Box := ⟨u.lo + v.lo, u.hi + v.hi⟩

private lemma Box.mem_add {u v : Box} {x y : ℝ} (hu : u.mem x) (hv : v.mem y) :
    (u.add v).mem (x + y) := by
  rcases hu with ⟨ul, uh⟩
  rcases hv with ⟨vl, vh⟩
  simp only [Box.add, Box.mem, Int.cast_add]
  constructor <;> linarith

private def Box.neg (u : Box) : Box := ⟨-u.hi, -u.lo⟩

private lemma Box.mem_neg {u : Box} {x : ℝ} (hu : u.mem x) :
    u.neg.mem (-x) := by
  rcases hu with ⟨ul, uh⟩
  simp only [Box.neg, Box.mem, Int.cast_neg]
  constructor <;> linarith

private def Box.sub (u v : Box) : Box := u.add v.neg

private lemma Box.mem_sub {u v : Box} {x y : ℝ} (hu : u.mem x) (hv : v.mem y) :
    (u.sub v).mem (x - y) := by
  simpa [Box.sub, sub_eq_add_neg] using Box.mem_add hu (Box.mem_neg hv)

private lemma mul_const_bounds {a b x : ℝ} (hx : a ≤ x ∧ x ≤ b) (c : ℝ) :
    min (a * c) (b * c) ≤ x * c ∧ x * c ≤ max (a * c) (b * c) := by
  rcases le_total 0 c with hc | hc
  · have h1 : a * c ≤ x * c := mul_le_mul_of_nonneg_right hx.1 hc
    have h2 : x * c ≤ b * c := mul_le_mul_of_nonneg_right hx.2 hc
    exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
  · have h1 : b * c ≤ x * c := mul_le_mul_of_nonpos_right hx.2 hc
    have h2 : x * c ≤ a * c := mul_le_mul_of_nonpos_right hx.1 hc
    exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩

private lemma const_mul_bounds (c : ℝ) {a b y : ℝ} (hy : a ≤ y ∧ y ≤ b) :
    min (c * a) (c * b) ≤ c * y ∧ c * y ≤ max (c * a) (c * b) := by
  simpa [mul_comm] using mul_const_bounds hy c

private def Box.mulRaw (u v : Box) : Box :=
  let p1 := u.lo * v.lo
  let p2 := u.lo * v.hi
  let p3 := u.hi * v.lo
  let p4 := u.hi * v.hi
  ⟨flDiv (minZ (minZ p1 p2) (minZ p3 p4)) S, clDiv (maxZ (maxZ p1 p2) (maxZ p3 p4)) S⟩

private def Box.mul (u v : Box) : Box :=
  withStrictBox u fun u' => withStrictBox v fun v' => Box.mulRaw u' v'

private lemma Box.mem_mul {u v : Box} {x y : ℝ} (hu : u.mem x) (hv : v.mem y) :
    (u.mul v).mem (x * y) := by
  simp only [Box.mul, withStrictBox_eq]
  have hx := mul_const_bounds hu (y * (S : ℝ))
  have ha := const_mul_bounds (u.lo : ℝ) hv
  have hb := const_mul_bounds (u.hi : ℝ) hv
  set mℤ : ℤ := minZ (minZ (u.lo * v.lo) (u.lo * v.hi)) (minZ (u.hi * v.lo) (u.hi * v.hi))
  set Mℤ : ℤ := maxZ (maxZ (u.lo * v.lo) (u.lo * v.hi)) (maxZ (u.hi * v.lo) (u.hi * v.hi))
  have hm : (mℤ : ℝ) ≤ (x * (S : ℝ)) * (y * (S : ℝ)) := by
    have hmin1 : (mℤ : ℝ) ≤ min ((u.lo : ℝ) * (v.lo : ℝ)) ((u.lo : ℝ) * (v.hi : ℝ)) := by
      simp only [mℤ, minZ_eq, Int.cast_min, Int.cast_mul]
      exact min_le_left _ _
    have hmin2 : (mℤ : ℝ) ≤ min ((u.hi : ℝ) * (v.lo : ℝ)) ((u.hi : ℝ) * (v.hi : ℝ)) := by
      simp only [mℤ, minZ_eq, Int.cast_min, Int.cast_mul]
      exact min_le_right _ _
    exact le_trans (le_min (le_trans hmin1 ha.1) (le_trans hmin2 hb.1)) hx.1
  have hM : (x * (S : ℝ)) * (y * (S : ℝ)) ≤ (Mℤ : ℝ) := by
    have hmax1 : max ((u.lo : ℝ) * (v.lo : ℝ)) ((u.lo : ℝ) * (v.hi : ℝ)) ≤ (Mℤ : ℝ) := by
      simp only [Mℤ, maxZ_eq, Int.cast_max, Int.cast_mul]
      exact le_max_left _ _
    have hmax2 : max ((u.hi : ℝ) * (v.lo : ℝ)) ((u.hi : ℝ) * (v.hi : ℝ)) ≤ (Mℤ : ℝ) := by
      simp only [Mℤ, maxZ_eq, Int.cast_max, Int.cast_mul]
      exact le_max_right _ _
    exact le_trans hx.2 (max_le (le_trans ha.2 hmax1) (le_trans hb.2 hmax2))
  constructor
  · have hfl := flDiv_mul_le mℤ S_pos_int
    have : (flDiv mℤ S : ℝ) * (S : ℝ) ≤ (x * y * (S : ℝ)) * (S : ℝ) := by
      calc (flDiv mℤ S : ℝ) * (S : ℝ) ≤ (mℤ : ℝ) := hfl
        _ ≤ (x * (S : ℝ)) * (y * (S : ℝ)) := hm
        _ = (x * y * (S : ℝ)) * (S : ℝ) := by ring
    exact le_of_mul_le_mul_right this S_pos
  · have hcl := le_clDiv_mul Mℤ S_pos_int
    have : (x * y * (S : ℝ)) * (S : ℝ) ≤ (clDiv Mℤ S : ℝ) * (S : ℝ) := by
      calc (x * y * (S : ℝ)) * (S : ℝ) = (x * (S : ℝ)) * (y * (S : ℝ)) := by ring
        _ ≤ (Mℤ : ℝ) := hM
        _ ≤ (clDiv Mℤ S : ℝ) * (S : ℝ) := hcl
    exact le_of_mul_le_mul_right this S_pos

private def Box.divPos (u : Box) (d : ℤ) : Box := ⟨flDiv u.lo d, clDiv u.hi d⟩

private lemma Box.mem_divPos {u : Box} {x : ℝ} {d : ℤ} (hd : 0 < d) (hu : u.mem x) :
    (u.divPos d).mem (x / (d : ℝ)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  constructor
  · have h1 := flDiv_mul_le u.lo hd
    have : (flDiv u.lo d : ℝ) * (d : ℝ) ≤ (x / (d : ℝ) * (S : ℝ)) * (d : ℝ) := by
      calc (flDiv u.lo d : ℝ) * (d : ℝ) ≤ (u.lo : ℝ) := h1
        _ ≤ x * (S : ℝ) := hu.1
        _ = (x / (d : ℝ) * (S : ℝ)) * (d : ℝ) := by field_simp [ne_of_gt hdR]
    exact le_of_mul_le_mul_right this hdR
  · have h2 := le_clDiv_mul u.hi hd
    have : (x / (d : ℝ) * (S : ℝ)) * (d : ℝ) ≤ (clDiv u.hi d : ℝ) * (d : ℝ) := by
      calc (x / (d : ℝ) * (S : ℝ)) * (d : ℝ) = x * (S : ℝ) := by field_simp [ne_of_gt hdR]
        _ ≤ (u.hi : ℝ) := hu.2
        _ ≤ (clDiv u.hi d : ℝ) * (d : ℝ) := h2
    exact le_of_mul_le_mul_right this hdR

private def Box.pow (u : Box) : ℕ → Box
  | 0 => Box.ofRat 1 1
  | n + 1 => withStrictBox (u.pow n) fun pn => u.mul pn

private lemma Box.mem_pow {u : Box} {x : ℝ} (hu : u.mem x) (n : ℕ) :
    (u.pow n).mem (x ^ n) := by
  induction n with
  | zero =>
    simpa [Box.pow] using Box.mem_ofRat 1 (by decide : (0 : ℤ) < 1)
  | succ n ih =>
    rw [Box.pow, withStrictBox_eq, pow_succ']
    exact Box.mem_mul hu ih

private def Box.taylorSum (y : Box) : ℕ → Box
  | 0 => Box.ofRat 0 1
  | n + 1 =>
    withStrictBox (Box.taylorSum y n) fun s =>
      s.add ((y.pow n).divPos (intFact n))

private lemma Box.mem_taylorSum {y : Box} {t : ℝ} (hy : y.mem t) (n : ℕ) :
    (Box.taylorSum y n).mem (∑ m ∈ Finset.range n, t ^ m / (m.factorial : ℝ)) := by
  induction n with
  | zero =>
    simpa [Box.taylorSum] using Box.mem_ofRat 0 (by decide : (0 : ℤ) < 1)
  | succ n ih =>
    rw [Finset.sum_range_succ, Box.taylorSum, withStrictBox_eq, intFact_eq]
    have hf : (0 : ℤ) < (n.factorial : ℤ) := Int.natCast_pos.mpr (Nat.factorial_pos n)
    have hterm := Box.mem_divPos hf (Box.mem_pow hy n)
    simpa using Box.mem_add ih hterm

private def Box.expPt (a : ℤ) : Box :=
  withStrictBox ⟨flDiv a 32, clDiv a 32⟩ fun y =>
  withStrictBox (Box.taylorSum y 25) fun p =>
  withStrictBox ⟨p.lo - 1, p.hi + 1⟩ fun w0 =>
  withStrictBox (w0.mul w0) fun w1 =>
  withStrictBox (w1.mul w1) fun w2 =>
  withStrictBox (w2.mul w2) fun w3 =>
  withStrictBox (w3.mul w3) fun w4 =>
  w4.mul w4

private lemma Box.mem_expPt (a : ℤ) (ha : -32 * S ≤ a ∧ a ≤ 32 * S) :
    (Box.expPt a).mem (Real.exp ((a : ℝ) / (S : ℝ))) := by
  set x : ℝ := (a : ℝ) / (S : ℝ)
  set t : ℝ := x / 32
  have hy : (⟨flDiv a 32, clDiv a 32⟩ : Box).mem t := by
    have hpt : (⟨a, a⟩ : Box).mem x := by
      simp [Box.mem, x, div_mul_cancel₀ _ S_ne_zero]
    simpa [Box.divPos, t] using Box.mem_divPos (by decide : (0 : ℤ) < 32) hpt
  have ht : |t| ≤ 1 := by
    have hal : (-32 : ℝ) * (S : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
    have hah : (a : ℝ) ≤ (32 : ℝ) * (S : ℝ) := by exact_mod_cast ha.2
    rw [abs_le]
    have hS : (0 : ℝ) < (S : ℝ) := S_pos
    constructor
    · simp only [t, x]
      rw [div_div, le_div_iff₀ (by positivity : (0 : ℝ) < (S : ℝ) * 32)]
      linarith
    · simp only [t, x]
      rw [div_div, div_le_iff₀ (by positivity : (0 : ℝ) < (S : ℝ) * 32)]
      linarith
  have hp := Box.mem_taylorSum hy 25
  have hbound := Real.exp_bound ht (by decide : 0 < 25)
  have hrem : |t| ^ 25 * ((Nat.succ 25 : ℝ) / ((Nat.factorial 25 : ℝ) * (25 : ℝ))) ≤ 1 / (S : ℝ) := by
    have hpow : |t| ^ 25 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
    have hfac : ((Nat.succ 25 : ℝ) / ((Nat.factorial 25 : ℝ) * (25 : ℝ))) ≤ 1 / (S : ℝ) := by
      norm_num [S, Nat.factorial]
    calc |t| ^ 25 * ((Nat.succ 25 : ℝ) / ((Nat.factorial 25 : ℝ) * (25 : ℝ)))
        ≤ 1 * (1 / (S : ℝ)) := mul_le_mul hpow hfac (by positivity) (by norm_num)
      _ = 1 / (S : ℝ) := one_mul _
  have habs : |Real.exp t - ∑ m ∈ Finset.range 25, t ^ m / (m.factorial : ℝ)| ≤ 1 / (S : ℝ) :=
    le_trans hbound hrem
  rw [abs_sub_le_iff] at habs
  set p := Box.taylorSum ⟨flDiv a 32, clDiv a 32⟩ 25
  have hw0 : (⟨p.lo - 1, p.hi + 1⟩ : Box).mem (Real.exp t) := by
    have h1 : (1 / (S : ℝ)) * (S : ℝ) = 1 := one_div_mul_cancel S_ne_zero
    have hlo : (p.lo : ℝ) - 1 ≤ Real.exp t * (S : ℝ) := by
      have := mul_le_mul_of_nonneg_right habs.2 (le_of_lt S_pos)
      linarith [hp.1]
    have hhi : Real.exp t * (S : ℝ) ≤ (p.hi : ℝ) + 1 := by
      have := mul_le_mul_of_nonneg_right habs.1 (le_of_lt S_pos)
      linarith [hp.2]
    simpa [Box.mem, Int.cast_sub, Int.cast_add] using And.intro hlo hhi
  have hw1 := Box.mem_mul hw0 hw0
  have hw2 := Box.mem_mul hw1 hw1
  have hw3 := Box.mem_mul hw2 hw2
  have hw4 := Box.mem_mul hw3 hw3
  have hw5 := Box.mem_mul hw4 hw4
  have hexp32 :
      ((((Real.exp t * Real.exp t) * (Real.exp t * Real.exp t)) *
        ((Real.exp t * Real.exp t) * (Real.exp t * Real.exp t))) *
       (((Real.exp t * Real.exp t) * (Real.exp t * Real.exp t)) *
        ((Real.exp t * Real.exp t) * (Real.exp t * Real.exp t)))) *
      ((((Real.exp t * Real.exp t) * (Real.exp t * Real.exp t)) *
        ((Real.exp t * Real.exp t) * (Real.exp t * Real.exp t))) *
       (((Real.exp t * Real.exp t) * (Real.exp t * Real.exp t)) *
        ((Real.exp t * Real.exp t) * (Real.exp t * Real.exp t)))) = Real.exp x := by
    simp only [← Real.exp_add]
    congr 1
    simp only [t]
    ring
  simpa only [Box.expPt, withStrictBox_eq, p, hexp32] using hw5

private def Box.expValid (b : Box) : Bool :=
  decide (-32 * S ≤ b.lo ∧ b.lo ≤ 32 * S ∧ -32 * S ≤ b.hi ∧ b.hi ≤ 32 * S)

private def Box.exp (b : Box) : Box :=
  withStrictBox b fun b' => ⟨(Box.expPt b'.lo).lo, (Box.expPt b'.hi).hi⟩

private lemma Box.mem_exp {b : Box} {x : ℝ} (hb : b.mem x) (hv : b.expValid = true) :
    b.exp.mem (Real.exp x) := by
  simp only [Box.exp, withStrictBox_eq]
  simp only [Box.expValid, decide_eq_true_eq] at hv
  have hlo := Box.mem_expPt b.lo ⟨hv.1, hv.2.1⟩
  have hhi := Box.mem_expPt b.hi ⟨hv.2.2.1, hv.2.2.2⟩
  have hexp_lo : Real.exp ((b.lo : ℝ) / (S : ℝ)) ≤ Real.exp x :=
    Real.exp_le_exp.mpr (Box.mem_lower hb)
  have hexp_hi : Real.exp x ≤ Real.exp ((b.hi : ℝ) / (S : ℝ)) :=
    Real.exp_le_exp.mpr (Box.mem_upper hb)
  have hS : (0 : ℝ) ≤ (S : ℝ) := le_of_lt S_pos
  exact ⟨le_trans hlo.1 (mul_le_mul_of_nonneg_right hexp_lo hS),
    le_trans (mul_le_mul_of_nonneg_right hexp_hi hS) hhi.2⟩

/-! ### Expressions for `radial`, `gap`, `k`, and exponent derivatives -/

private noncomputable def radialDl (s l : ℝ) : ℝ :=
  -s * Real.exp (l * (-s)) -
    2 * s * (s ^ 2 * Real.exp (l * s ^ 2) + (2 * s ^ 2 - 1) * Real.exp (l * (2 * s ^ 2 - 1)))

private noncomputable def gapDl (s l : ℝ) : ℝ :=
  (-4 * s) * Real.exp (l * (-s)) + (4 * s ^ 2) * Real.exp (l * s ^ 2) +
    2 * (2 * s ^ 2 - 1) * Real.exp (l * (2 * s ^ 2 - 1)) +
    (3 / 2 : ℝ) * Real.exp (l * (-1 / 2)) + Real.exp (l * (-1))

private lemma gap_square_eq (s l : ℝ) :
    gap l (square s) =
      4 * Real.exp (l * (-s)) + 4 * Real.exp (l * s ^ 2) + 2 * Real.exp (l * (2 * s ^ 2 - 1)) -
        (6 + 3 * Real.exp (l * (-1 / 2)) + Real.exp (l * (-1))) := by
  unfold gap energyAt familyEnergy Foundation.depthEnergy gaussian square endpoint
  have h0 : l * (-0) = 0 := by ring
  have h0' : l * (0 * (1 / 2 : ℝ)) = 0 := by ring
  have h1 : l * (2 * (0 : ℝ) ^ 2 - 1) = l * (-1) := by ring
  have h2 : l * (2 * (1 / 2 : ℝ) ^ 2 - 1) = l * (-1 / 2) := by ring
  have h3 : l * -(1 / 2 : ℝ) = l * (-1 / 2) := by ring
  have hss : s * s = s ^ 2 := by ring
  rw [h0, h0', h1, h2, h3, hss, Real.exp_zero]
  ring

private lemma hasDerivAt_exp_mul_const (c l : ℝ) :
    HasDerivAt (fun x => Real.exp (x * c)) (c * Real.exp (l * c)) l :=
  (((hasDerivAt_id' l).mul_const c).exp).congr_deriv (by ring)

private lemma hasDerivAt_radial_l (s l : ℝ) :
    HasDerivAt (fun x => radial s x) (radialDl s l) l := by
  unfold radial gaussian radialDl
  have h1 := hasDerivAt_exp_mul_const (-s) l
  have h2 := hasDerivAt_exp_mul_const (s ^ 2) l
  have h3 := hasDerivAt_exp_mul_const (2 * s ^ 2 - 1) l
  exact (h1.sub ((h2.add h3).const_mul (2 * s))).congr_deriv (by ring)

private lemma hasDerivAt_gap_l (s l : ℝ) :
    HasDerivAt (fun x => gap x (square s)) (gapDl s l) l := by
  have heq : (fun x => gap x (square s)) =
      fun x => 4 * Real.exp (x * (-s)) + 4 * Real.exp (x * s ^ 2) +
        2 * Real.exp (x * (2 * s ^ 2 - 1)) -
        (6 + 3 * Real.exp (x * (-1 / 2)) + Real.exp (x * (-1))) := by
    ext x
    exact gap_square_eq s x
  rw [heq]
  unfold gapDl
  have h1 := (hasDerivAt_exp_mul_const (-s) l).const_mul 4
  have h2 := (hasDerivAt_exp_mul_const (s ^ 2) l).const_mul 4
  have h3 := (hasDerivAt_exp_mul_const (2 * s ^ 2 - 1) l).const_mul 2
  have h4 := (hasDerivAt_const l (6 : ℝ)).add ((hasDerivAt_exp_mul_const (-1 / 2 : ℝ) l).const_mul 3)
  have h5 := hasDerivAt_exp_mul_const (-1 : ℝ) l
  exact (((h1.add h2).add h3).sub (h4.add h5)).congr_deriv (by ring)

private lemma hasDerivAt_gap_s (l s : ℝ) :
    HasDerivAt (fun t => gap l (square t)) (-4 * l * radial s l) s := by
  have heq : (fun t => gap l (square t)) =
      fun t => 4 * Real.exp (l * (-t)) + 4 * Real.exp (l * t ^ 2) +
        2 * Real.exp (l * (2 * t ^ 2 - 1)) -
        (6 + 3 * Real.exp (l * (-1 / 2)) + Real.exp (l * (-1))) := by
    ext t
    exact gap_square_eq t l
  rw [heq]
  unfold radial gaussian
  have ht1 : HasDerivAt (fun t : ℝ => l * (-t)) (-l) s :=
    ((hasDerivAt_id' s).neg.const_mul l).congr_deriv (by ring)
  have ht2 : HasDerivAt (fun t : ℝ => l * t ^ 2) (2 * l * s) s :=
    (((hasDerivAt_pow 2 s).const_mul l)).congr_deriv (by ring)
  have ht3 : HasDerivAt (fun t : ℝ => l * (2 * t ^ 2 - 1)) (4 * l * s) s :=
    ((((hasDerivAt_pow 2 s).const_mul 2).sub (hasDerivAt_const s 1)).const_mul l).congr_deriv (by ring)
  have h1 := ht1.exp.const_mul 4
  have h2 := ht2.exp.const_mul 4
  have h3 := ht3.exp.const_mul 2
  have hc := hasDerivAt_const s (6 + 3 * Real.exp (l * (-1 / 2)) + Real.exp (l * (-1)))
  exact (((h1.add h2).add h3).sub hc).congr_deriv (by ring)

private lemma radial_strictAnti_s {l t₁ t₂ : ℝ} (hl : 0 < l) (ht₁ : 0 < t₁) (h12 : t₁ < t₂) :
    radial t₂ l < radial t₁ l := by
  unfold radial gaussian
  have hsq : t₁ ^ 2 < t₂ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos ht₁, abs_of_pos (lt_trans ht₁ h12)]; exact h12)
  have he1 : Real.exp (l * (-t₂)) < Real.exp (l * (-t₁)) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (neg_lt_neg h12) hl)
  have he2 : Real.exp (l * t₁ ^ 2) < Real.exp (l * t₂ ^ 2) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hsq hl)
  have he3 : Real.exp (l * (2 * t₁ ^ 2 - 1)) < Real.exp (l * (2 * t₂ ^ 2 - 1)) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) hl)
  have hpos : 0 < Real.exp (l * t₁ ^ 2) + Real.exp (l * (2 * t₁ ^ 2 - 1)) := by positivity
  have hmul : 2 * t₁ * (Real.exp (l * t₁ ^ 2) + Real.exp (l * (2 * t₁ ^ 2 - 1))) <
      2 * t₂ * (Real.exp (l * t₂ ^ 2) + Real.exp (l * (2 * t₂ ^ 2 - 1))) := by
    calc 2 * t₁ * (Real.exp (l * t₁ ^ 2) + Real.exp (l * (2 * t₁ ^ 2 - 1)))
        < 2 * t₂ * (Real.exp (l * t₁ ^ 2) + Real.exp (l * (2 * t₁ ^ 2 - 1))) :=
          mul_lt_mul_of_pos_right (by linarith) hpos
      _ < 2 * t₂ * (Real.exp (l * t₂ ^ 2) + Real.exp (l * (2 * t₂ ^ 2 - 1))) :=
          mul_lt_mul_of_pos_left (add_lt_add he2 he3) (by linarith)
  linarith

/-! ### Box evaluators and soundness -/

private def radialBox (s l : Box) : Box :=
  let s2 := s.mul s
  let u3 := ((Box.ofRat 2 1).mul s2).sub (Box.ofRat 1 1)
  let e1 := (l.mul s.neg).exp
  let e2 := (l.mul s2).exp
  let e3 := (l.mul u3).exp
  e1.sub (((Box.ofRat 2 1).mul s).mul (e2.add e3))

private lemma mem_radialBox {sB lB : Box} {s l : ℝ} (hs : sB.mem s) (hl : lB.mem l)
    (hv1 : (lB.mul sB.neg).expValid = true := by decide)
    (hv2 : (lB.mul (sB.mul sB)).expValid = true := by decide)
    (hv3 : (lB.mul (((Box.ofRat 2 1).mul (sB.mul sB)).sub (Box.ofRat 1 1))).expValid = true := by decide) :
    (radialBox sB lB).mem (radial s l) := by
  unfold radial gaussian radialBox
  have hs2 : (sB.mul sB).mem (s ^ 2) := by simpa [sq] using Box.mem_mul hs hs
  have h2 : (Box.ofRat 2 1).mem 2 := Box.mem_ofRat_eq 2 1 2
  have h1 : (Box.ofRat 1 1).mem 1 := Box.mem_ofRat_eq 1 1 1
  have hu3 := Box.mem_sub (Box.mem_mul h2 hs2) h1
  have he1 := Box.mem_exp (Box.mem_mul hl (Box.mem_neg hs)) hv1
  have he2 := Box.mem_exp (Box.mem_mul hl hs2) hv2
  have he3 := Box.mem_exp (Box.mem_mul hl hu3) hv3
  exact Box.mem_sub he1 (Box.mem_mul (Box.mem_mul h2 hs) (Box.mem_add he2 he3))

private def gapBox (s l : Box) : Box :=
  let s2 := s.mul s
  let u3 := ((Box.ofRat 2 1).mul s2).sub (Box.ofRat 1 1)
  let e1 := (l.mul s.neg).exp
  let e2 := (l.mul s2).exp
  let e3 := (l.mul u3).exp
  let eh := (l.mul (Box.ofRat (-1) 2)).exp
  let em := (l.mul (Box.ofRat (-1) 1)).exp
  let pos := (((Box.ofRat 4 1).mul e1).add ((Box.ofRat 4 1).mul e2)).add ((Box.ofRat 2 1).mul e3)
  let ref := ((Box.ofRat 6 1).add ((Box.ofRat 3 1).mul eh)).add em
  pos.sub ref

private lemma mem_gapBox {sB lB : Box} {s l : ℝ} (hs : sB.mem s) (hl : lB.mem l)
    (hv1 : (lB.mul sB.neg).expValid = true := by decide)
    (hv2 : (lB.mul (sB.mul sB)).expValid = true := by decide)
    (hv3 : (lB.mul (((Box.ofRat 2 1).mul (sB.mul sB)).sub (Box.ofRat 1 1))).expValid = true := by decide)
    (hvh : (lB.mul (Box.ofRat (-1) 2)).expValid = true := by decide)
    (hvm : (lB.mul (Box.ofRat (-1) 1)).expValid = true := by decide) :
    (gapBox sB lB).mem (gap l (square s)) := by
  rw [gap_square_eq]
  unfold gapBox
  have hs2 : (sB.mul sB).mem (s ^ 2) := by simpa [sq] using Box.mem_mul hs hs
  have h1 : (Box.ofRat 1 1).mem 1 := Box.mem_ofRat_eq 1 1 1
  have h2 : (Box.ofRat 2 1).mem 2 := Box.mem_ofRat_eq 2 1 2
  have h3 : (Box.ofRat 3 1).mem 3 := Box.mem_ofRat_eq 3 1 3
  have h4 : (Box.ofRat 4 1).mem 4 := Box.mem_ofRat_eq 4 1 4
  have h6 : (Box.ofRat 6 1).mem 6 := Box.mem_ofRat_eq 6 1 6
  have hmh : (Box.ofRat (-1) 2).mem (-1 / 2 : ℝ) := Box.mem_ofRat_eq (-1) 2 (-1 / 2)
  have hmm : (Box.ofRat (-1) 1).mem (-1 : ℝ) := Box.mem_ofRat_eq (-1) 1 (-1)
  have hu3 := Box.mem_sub (Box.mem_mul h2 hs2) h1
  have he1 := Box.mem_exp (Box.mem_mul hl (Box.mem_neg hs)) hv1
  have he2 := Box.mem_exp (Box.mem_mul hl hs2) hv2
  have he3 := Box.mem_exp (Box.mem_mul hl hu3) hv3
  have heh := Box.mem_exp (Box.mem_mul hl hmh) hvh
  have hem := Box.mem_exp (Box.mem_mul hl hmm) hvm
  exact Box.mem_sub
    (Box.mem_add (Box.mem_add (Box.mem_mul h4 he1) (Box.mem_mul h4 he2)) (Box.mem_mul h2 he3))
    (Box.mem_add (Box.mem_add h6 (Box.mem_mul h3 heh)) hem)

private def radialDlBox (s l : Box) : Box :=
  let s2 := s.mul s
  let u3 := ((Box.ofRat 2 1).mul s2).sub (Box.ofRat 1 1)
  let e1 := (l.mul s.neg).exp
  let e2 := (l.mul s2).exp
  let e3 := (l.mul u3).exp
  (s.neg.mul e1).sub (((Box.ofRat 2 1).mul s).mul ((s2.mul e2).add (u3.mul e3)))

private lemma mem_radialDlBox {sB lB : Box} {s l : ℝ} (hs : sB.mem s) (hl : lB.mem l)
    (hv1 : (lB.mul sB.neg).expValid = true := by decide)
    (hv2 : (lB.mul (sB.mul sB)).expValid = true := by decide)
    (hv3 : (lB.mul (((Box.ofRat 2 1).mul (sB.mul sB)).sub (Box.ofRat 1 1))).expValid = true := by decide) :
    (radialDlBox sB lB).mem (radialDl s l) := by
  unfold radialDl radialDlBox
  have hs2 : (sB.mul sB).mem (s ^ 2) := by simpa [sq] using Box.mem_mul hs hs
  have h1 : (Box.ofRat 1 1).mem 1 := Box.mem_ofRat_eq 1 1 1
  have h2 : (Box.ofRat 2 1).mem 2 := Box.mem_ofRat_eq 2 1 2
  have hu3 := Box.mem_sub (Box.mem_mul h2 hs2) h1
  have he1 := Box.mem_exp (Box.mem_mul hl (Box.mem_neg hs)) hv1
  have he2 := Box.mem_exp (Box.mem_mul hl hs2) hv2
  have he3 := Box.mem_exp (Box.mem_mul hl hu3) hv3
  exact Box.mem_sub (Box.mem_mul (Box.mem_neg hs) he1)
    (Box.mem_mul (Box.mem_mul h2 hs) (Box.mem_add (Box.mem_mul hs2 he2) (Box.mem_mul hu3 he3)))

private def gapDlBox (s l : Box) : Box :=
  let s2 := s.mul s
  let u3 := ((Box.ofRat 2 1).mul s2).sub (Box.ofRat 1 1)
  let e1 := (l.mul s.neg).exp
  let e2 := (l.mul s2).exp
  let e3 := (l.mul u3).exp
  let eh := (l.mul (Box.ofRat (-1) 2)).exp
  let em := (l.mul (Box.ofRat (-1) 1)).exp
  let p1 := ((Box.ofRat (-4) 1).mul s).mul e1
  let p2 := ((Box.ofRat 4 1).mul s2).mul e2
  let p3 := ((Box.ofRat 2 1).mul u3).mul e3
  let p4 := (Box.ofRat 3 2).mul eh
  (((p1.add p2).add p3).add p4).add em

private lemma mem_gapDlBox {sB lB : Box} {s l : ℝ} (hs : sB.mem s) (hl : lB.mem l)
    (hv1 : (lB.mul sB.neg).expValid = true := by decide)
    (hv2 : (lB.mul (sB.mul sB)).expValid = true := by decide)
    (hv3 : (lB.mul (((Box.ofRat 2 1).mul (sB.mul sB)).sub (Box.ofRat 1 1))).expValid = true := by decide)
    (hvh : (lB.mul (Box.ofRat (-1) 2)).expValid = true := by decide)
    (hvm : (lB.mul (Box.ofRat (-1) 1)).expValid = true := by decide) :
    (gapDlBox sB lB).mem (gapDl s l) := by
  unfold gapDl gapDlBox
  have hs2 : (sB.mul sB).mem (s ^ 2) := by simpa [sq] using Box.mem_mul hs hs
  have h1 : (Box.ofRat 1 1).mem 1 := Box.mem_ofRat_eq 1 1 1
  have h2 : (Box.ofRat 2 1).mem 2 := Box.mem_ofRat_eq 2 1 2
  have h4 : (Box.ofRat 4 1).mem 4 := Box.mem_ofRat_eq 4 1 4
  have hm4 : (Box.ofRat (-4) 1).mem (-4 : ℝ) := Box.mem_ofRat_eq (-4) 1 (-4)
  have h32 : (Box.ofRat 3 2).mem (3 / 2 : ℝ) := Box.mem_ofRat_eq 3 2 (3 / 2)
  have hmh : (Box.ofRat (-1) 2).mem (-1 / 2 : ℝ) := Box.mem_ofRat_eq (-1) 2 (-1 / 2)
  have hmm : (Box.ofRat (-1) 1).mem (-1 : ℝ) := Box.mem_ofRat_eq (-1) 1 (-1)
  have hu3 := Box.mem_sub (Box.mem_mul h2 hs2) h1
  have he1 := Box.mem_exp (Box.mem_mul hl (Box.mem_neg hs)) hv1
  have he2 := Box.mem_exp (Box.mem_mul hl hs2) hv2
  have he3 := Box.mem_exp (Box.mem_mul hl hu3) hv3
  have heh := Box.mem_exp (Box.mem_mul hl hmh) hvh
  have hem := Box.mem_exp (Box.mem_mul hl hmm) hvm
  exact Box.mem_add (Box.mem_add (Box.mem_add (Box.mem_add
    (Box.mem_mul (Box.mem_mul hm4 hs) he1)
    (Box.mem_mul (Box.mem_mul h4 hs2) he2))
    (Box.mem_mul (Box.mem_mul h2 hu3) he3))
    (Box.mem_mul h32 heh)) hem

private def kBox (l s : Box) : Box :=
  let s2 := s.mul s
  let u3 := ((Box.ofRat 2 1).mul s2).sub (Box.ofRat 1 1)
  let e1 := (l.mul s.neg).exp
  let e3 := (l.mul u3).exp
  let t1 := ((l.mul s).sub (Box.ofRat 1 1)).mul e1
  let t2 := (((Box.ofRat 4 1).mul s).mul ((Box.ofRat 1 1).add (((Box.ofRat 2 1).mul l).mul s2))).mul e3
  t1.add t2

private lemma mem_kBox {lB sB : Box} {l s : ℝ} (hl : lB.mem l) (hs : sB.mem s)
    (hv1 : (lB.mul sB.neg).expValid = true := by decide)
    (hv3 : (lB.mul (((Box.ofRat 2 1).mul (sB.mul sB)).sub (Box.ofRat 1 1))).expValid = true := by decide) :
    (kBox lB sB).mem (k l s) := by
  unfold k gaussian kBox
  have hs2 : (sB.mul sB).mem (s ^ 2) := by simpa [sq] using Box.mem_mul hs hs
  have h1 : (Box.ofRat 1 1).mem 1 := Box.mem_ofRat_eq 1 1 1
  have h2 : (Box.ofRat 2 1).mem 2 := Box.mem_ofRat_eq 2 1 2
  have h4 : (Box.ofRat 4 1).mem 4 := Box.mem_ofRat_eq 4 1 4
  have hu3 := Box.mem_sub (Box.mem_mul h2 hs2) h1
  have he1 := Box.mem_exp (Box.mem_mul hl (Box.mem_neg hs)) hv1
  have he3 := Box.mem_exp (Box.mem_mul hl hu3) hv3
  exact Box.mem_add
    (Box.mem_mul (Box.mem_sub (Box.mem_mul hl hs) h1) he1)
    (Box.mem_mul (Box.mem_mul (Box.mem_mul h4 hs) (Box.mem_add h1 (Box.mem_mul (Box.mem_mul h2 hl) hs2))) he3)

/-! ### Concrete boxes and rational witnesses for `PD-N11` -/

private def sWide : Box := Box.hull (Box.ofRat 15095585984 (10 ^ 11)) (Box.ofRat 15095585986 (10 ^ 11))
private def lWide : Box := Box.hull (Box.ofRat 688616081062 (10 ^ 11)) (Box.ofRat 688616081064 (10 ^ 11))
private def sLoBox : Box := Box.ofRat 15095585984919 (10 ^ 14)
private def sHiBox : Box := Box.ofRat 15095585984920 (10 ^ 14)
private def sNarrow : Box := Box.hull sLoBox sHiBox
private def l1Box : Box := Box.ofRat 68861608106282909 (10 ^ 16)
private def l2Box : Box := Box.ofRat 68861608106273880 (10 ^ 16)
private def klLoBox : Box := Box.ofRat 659852651946710 (10 ^ 14)
private def klHiBox : Box := Box.ofRat 659852651946757 (10 ^ 14)

private lemma mem_sWide {t : ℝ} (ht : t ∈ Icc (15095585984 / 10 ^ 11 : ℝ) (15095585986 / 10 ^ 11 : ℝ)) :
    sWide.mem t :=
  Box.mem_hull_of_Icc
    (Box.mem_ofRat_eq 15095585984 (10 ^ 11) (15095585984 / 10 ^ 11))
    (Box.mem_ofRat_eq 15095585986 (10 ^ 11) (15095585986 / 10 ^ 11))
    ht

private lemma mem_lWide {x : ℝ} (hx : x ∈ Icc (688616081062 / 10 ^ 11 : ℝ) (688616081064 / 10 ^ 11 : ℝ)) :
    lWide.mem x :=
  Box.mem_hull_of_Icc
    (Box.mem_ofRat_eq 688616081062 (10 ^ 11) (688616081062 / 10 ^ 11))
    (Box.mem_ofRat_eq 688616081064 (10 ^ 11) (688616081064 / 10 ^ 11))
    hx

private lemma radial_strictAntiOn_lWide {t : ℝ}
    (ht : t ∈ Icc (15095585984 / 10 ^ 11 : ℝ) (15095585986 / 10 ^ 11 : ℝ)) :
    StrictAntiOn (fun x => radial t x) (Icc (688616081062 / 10 ^ 11 : ℝ) (688616081064 / 10 ^ 11 : ℝ)) := by
  have hv1 : (lWide.mul sWide.neg).expValid = true := by decide
  have hv2 : (lWide.mul (sWide.mul sWide)).expValid = true := by decide
  have hv3 : (lWide.mul (((Box.ofRat 2 1).mul (sWide.mul sWide)).sub (Box.ofRat 1 1))).expValid = true := by decide
  have hneg : (radialDlBox sWide lWide).hi < 0 := by decide
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · intro x _
    exact (hasDerivAt_radial_l t x).continuousAt.continuousWithinAt
  · intro x hx
    rw [(hasDerivAt_radial_l t x).deriv]
    have hxIcc : x ∈ Icc (688616081062 / 10 ^ 11 : ℝ) (688616081064 / 10 ^ 11 : ℝ) := by
      rw [interior_Icc] at hx
      exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hm := mem_radialDlBox (mem_sWide ht) (mem_lWide hxIcc) hv1 hv2 hv3
    exact Box.neg_of_hi hm hneg

private lemma gap_strictAntiOn_lWide {t : ℝ}
    (ht : t ∈ Icc (15095585984 / 10 ^ 11 : ℝ) (15095585986 / 10 ^ 11 : ℝ)) :
    StrictAntiOn (fun x => gap x (square t)) (Icc (688616081062 / 10 ^ 11 : ℝ) (688616081064 / 10 ^ 11 : ℝ)) := by
  have hv1 : (lWide.mul sWide.neg).expValid = true := by decide
  have hv2 : (lWide.mul (sWide.mul sWide)).expValid = true := by decide
  have hv3 : (lWide.mul (((Box.ofRat 2 1).mul (sWide.mul sWide)).sub (Box.ofRat 1 1))).expValid = true := by decide
  have hvh : (lWide.mul (Box.ofRat (-1) 2)).expValid = true := by decide
  have hvm : (lWide.mul (Box.ofRat (-1) 1)).expValid = true := by decide
  have hneg : (gapDlBox sWide lWide).hi < 0 := by decide
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · intro x _
    exact (hasDerivAt_gap_l t x).continuousAt.continuousWithinAt
  · intro x hx
    rw [(hasDerivAt_gap_l t x).deriv]
    have hxIcc : x ∈ Icc (688616081062 / 10 ^ 11 : ℝ) (688616081064 / 10 ^ 11 : ℝ) := by
      rw [interior_Icc] at hx
      exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hm := mem_gapDlBox (mem_sWide ht) (mem_lWide hxIcc) hv1 hv2 hv3 hvh hvm
    exact Box.neg_of_hi hm hneg

private lemma cert_rad_sLo_l1 :
    0 < radial (15095585984919 / 10 ^ 14 : ℝ) (68861608106282909 / 10 ^ 16 : ℝ) :=
  Box.pos_of_lo
    (mem_radialBox
      (Box.mem_ofRat_eq 15095585984919 (10 ^ 14) _)
      (Box.mem_ofRat_eq 68861608106282909 (10 ^ 16) _))
    (by decide)

private lemma cert_gap_sLo_l1 :
    gap (68861608106282909 / 10 ^ 16 : ℝ) (square (15095585984919 / 10 ^ 14 : ℝ)) < 0 :=
  Box.neg_of_hi
    (mem_gapBox
      (Box.mem_ofRat_eq 15095585984919 (10 ^ 14) _)
      (Box.mem_ofRat_eq 68861608106282909 (10 ^ 16) _))
    (by decide)

private lemma cert_rad_sHi_l2 :
    radial (15095585984920 / 10 ^ 14 : ℝ) (68861608106273880 / 10 ^ 16 : ℝ) < 0 :=
  Box.neg_of_hi
    (mem_radialBox
      (Box.mem_ofRat_eq 15095585984920 (10 ^ 14) _)
      (Box.mem_ofRat_eq 68861608106273880 (10 ^ 16) _))
    (by decide)

private lemma cert_gap_sHi_l2 :
    0 < gap (68861608106273880 / 10 ^ 16 : ℝ) (square (15095585984920 / 10 ^ 14 : ℝ)) :=
  Box.pos_of_lo
    (mem_gapBox
      (Box.mem_ofRat_eq 15095585984920 (10 ^ 14) _)
      (Box.mem_ofRat_eq 68861608106273880 (10 ^ 16) _))
    (by decide)

private lemma cert_k_lo {t : ℝ} (ht : sNarrow.mem t) :
    k (659852651946710 / 10 ^ 14 : ℝ) t < 0 :=
  Box.neg_of_hi
    (mem_kBox (Box.mem_ofRat_eq 659852651946710 (10 ^ 14) _) ht)
    (by decide)

private lemma cert_k_hi {t : ℝ} (ht : sNarrow.mem t) :
    0 < k (659852651946757 / 10 ^ 14 : ℝ) t :=
  Box.pos_of_lo
    (mem_kBox (Box.mem_ofRat_eq 659852651946757 (10 ^ 14) _) ht)
    (by decide)

private lemma le_pow80_of_pow5 {x : ℝ} (h5 : (111925072 / 10 ^ 8 : ℝ) ≤ x ^ 5) :
    (6065101 / 10 ^ 6 : ℝ) ≤ x ^ 80 := by
  have ha1 : (125272217 / 10 ^ 8 : ℝ) ≤ x ^ 10 := by
    calc (125272217 / 10 ^ 8 : ℝ) ≤ (111925072 / 10 ^ 8 : ℝ) ^ 2 := by norm_num
      _ ≤ (x ^ 5) ^ 2 := pow_le_pow_left₀ (by norm_num) h5 2
      _ = x ^ 10 := by rw [← pow_mul]
  have ha2 : (156931283 / 10 ^ 8 : ℝ) ≤ x ^ 20 := by
    calc (156931283 / 10 ^ 8 : ℝ) ≤ (125272217 / 10 ^ 8 : ℝ) ^ 2 := by norm_num
      _ ≤ (x ^ 10) ^ 2 := pow_le_pow_left₀ (by norm_num) ha1 2
      _ = x ^ 20 := by rw [← pow_mul]
  have ha3 : (246274275 / 10 ^ 8 : ℝ) ≤ x ^ 40 := by
    calc (246274275 / 10 ^ 8 : ℝ) ≤ (156931283 / 10 ^ 8 : ℝ) ^ 2 := by norm_num
      _ ≤ (x ^ 20) ^ 2 := pow_le_pow_left₀ (by norm_num) ha2 2
      _ = x ^ 40 := by rw [← pow_mul]
  calc (6065101 / 10 ^ 6 : ℝ) ≤ (246274275 / 10 ^ 8 : ℝ) ^ 2 := by norm_num
    _ ≤ (x ^ 40) ^ 2 := pow_le_pow_left₀ (by norm_num) ha3 2
    _ = x ^ 80 := by rw [← pow_mul]

private lemma pow80_le_of_pow5 {y : ℝ} (hy : 0 ≤ y) (h5 : y ^ 5 ≤ 107728401 / 10 ^ 8) :
    y ^ 80 ≤ 3290664 / 10 ^ 6 := by
  have hb1 : y ^ 10 ≤ 116054084 / 10 ^ 8 := by
    calc y ^ 10 = (y ^ 5) ^ 2 := by rw [← pow_mul]
      _ ≤ (107728401 / 10 ^ 8 : ℝ) ^ 2 := pow_le_pow_left₀ (pow_nonneg hy 5) h5 2
      _ ≤ 116054084 / 10 ^ 8 := by norm_num
  have hb2 : y ^ 20 ≤ 134685505 / 10 ^ 8 := by
    calc y ^ 20 = (y ^ 10) ^ 2 := by rw [← pow_mul]
      _ ≤ (116054084 / 10 ^ 8 : ℝ) ^ 2 := pow_le_pow_left₀ (pow_nonneg hy 10) hb1 2
      _ ≤ 134685505 / 10 ^ 8 := by norm_num
  have hb3 : y ^ 40 ≤ 181401853 / 10 ^ 8 := by
    calc y ^ 40 = (y ^ 20) ^ 2 := by rw [← pow_mul]
      _ ≤ (134685505 / 10 ^ 8 : ℝ) ^ 2 := pow_le_pow_left₀ (pow_nonneg hy 20) hb2 2
      _ ≤ 181401853 / 10 ^ 8 := by norm_num
  calc y ^ 80 = (y ^ 40) ^ 2 := by rw [← pow_mul]
    _ ≤ (181401853 / 10 ^ 8 : ℝ) ^ 2 := pow_le_pow_left₀ (pow_nonneg hy 40) hb3 2
    _ ≤ 3290664 / 10 ^ 6 := by norm_num

private lemma tail_combine {u v : ℝ} (hu : (6065101 / 10 ^ 6 : ℝ) ≤ u) (hv : v ≤ 3290664 / 10 ^ 6) :
    (50977 / 10000 : ℝ) < 4 * (u - v) - 6 := by
  linarith

private lemma tail_const_bound {t : ℝ} (ht : (15095585984919 / 10 ^ 14 : ℝ) ≤ t) :
    (50977 / 10000 : ℝ) < 4 * ((1 + t ^ 2) ^ 80 - (1015 / 1000 : ℝ) ^ 80) - 6 := by
  have hlo : (1509558 / 10 ^ 7 : ℝ) ≤ t := le_trans (by norm_num) ht
  have hsq : 1 + (1509558 / 10 ^ 7 : ℝ) ^ 2 ≤ 1 + t ^ 2 :=
    add_le_add_right (pow_le_pow_left₀ (by norm_num) hlo 2) 1
  have ha5 : (111925072 / 10 ^ 8 : ℝ) ≤ (1 + t ^ 2) ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) hsq 5)
  have hb5 : (1015 / 1000 : ℝ) ^ 5 ≤ 107728401 / 10 ^ 8 := by norm_num
  exact tail_combine (le_pow80_of_pow5 ha5) (pow80_le_of_pow5 (by norm_num) hb5)

theorem n11_proof : n11Spec := by
  intro p_s p_l L hsq hsoft
  rcases hsq with ⟨hsIcc, hlIcc, hrad, hgap⟩
  set sLo : ℝ := 15095585984919 / 10 ^ 14
  set sHi : ℝ := 15095585984920 / 10 ^ 14
  set l1 : ℝ := 68861608106282909 / 10 ^ 16
  set l2 : ℝ := 68861608106273880 / 10 ^ 16
  have hsLoMem : sLoBox.mem sLo := Box.mem_ofRat_eq 15095585984919 (10 ^ 14) sLo
  have hsHiMem : sHiBox.mem sHi := Box.mem_ofRat_eq 15095585984920 (10 ^ 14) sHi
  have hsLoWide : sLo ∈ Icc (15095585984 / 10 ^ 11 : ℝ) (15095585986 / 10 ^ 11 : ℝ) := by
    norm_num [sLo]
  have hsHiWide : sHi ∈ Icc (15095585984 / 10 ^ 11 : ℝ) (15095585986 / 10 ^ 11 : ℝ) := by
    norm_num [sHi]
  have hl1Wide : l1 ∈ Icc (688616081062 / 10 ^ 11 : ℝ) (688616081064 / 10 ^ 11 : ℝ) := by
    norm_num [l1]
  have hl2Wide : l2 ∈ Icc (688616081062 / 10 ^ 11 : ℝ) (688616081064 / 10 ^ 11 : ℝ) := by
    norm_num [l2]
  have hlpos : 0 < p_l := by linarith [hlIcc.1]
  have hspos : 0 < p_s := by linarith [hsIcc.1]
  have hs_ge : sLo ≤ p_s := by
    by_contra hlt
    have hslt : p_s < sLo := lt_of_not_ge hlt
    have hrad_sLo_l : radial sLo p_l < 0 := by
      have := radial_strictAnti_s hlpos hspos hslt
      linarith [hrad]
    have hrad_sLo_l1 : 0 < radial sLo l1 := cert_rad_sLo_l1
    have hgap_sLo_l1 : gap l1 (square sLo) < 0 := cert_gap_sLo_l1
    have hl1_lt_l : l1 < p_l := by
      by_contra hge
      have hle : p_l ≤ l1 := le_of_not_gt hge
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · linarith
      · have := radial_strictAntiOn_lWide hsLoWide hlIcc hl1Wide hlt'
        linarith
    have hgap_sLo_l : gap p_l (square sLo) < 0 := by
      have := gap_strictAntiOn_lWide hsLoWide hl1Wide hlIcc hl1_lt_l
      linarith
    have hmono : MonotoneOn (fun t => gap p_l (square t)) (Icc p_s sLo) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro t _
        exact (hasDerivAt_gap_s p_l t).continuousAt.continuousWithinAt
      · intro t _
        exact (hasDerivAt_gap_s p_l t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hasDerivAt_gap_s p_l t).deriv]
        rw [interior_Icc] at ht
        have hrad_neg : radial t p_l < 0 := by
          have := radial_strictAnti_s hlpos hspos ht.1
          linarith [hrad]
        nlinarith
    have hge0 : 0 ≤ gap p_l (square sLo) := by
      have := hmono ⟨le_refl p_s, le_of_lt hslt⟩ ⟨le_of_lt hslt, le_refl sLo⟩ (le_of_lt hslt)
      linarith [hgap]
    linarith
  have hs_le : p_s ≤ sHi := by
    by_contra hgt
    have hsgt : sHi < p_s := lt_of_not_ge hgt
    have hsHi_pos : 0 < sHi := by norm_num [sHi]
    have hrad_sHi_l : 0 < radial sHi p_l := by
      have := radial_strictAnti_s hlpos hsHi_pos hsgt
      linarith [hrad]
    have hrad_sHi_l2 : radial sHi l2 < 0 := cert_rad_sHi_l2
    have hgap_sHi_l2 : 0 < gap l2 (square sHi) := cert_gap_sHi_l2
    have hl_lt_l2 : p_l < l2 := by
      by_contra hge
      have hle : l2 ≤ p_l := le_of_not_gt hge
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · linarith
      · have := radial_strictAntiOn_lWide hsHiWide hl2Wide hlIcc hlt'
        linarith
    have hl2_pos : 0 < l2 := by norm_num [l2]
    have hmono : MonotoneOn (fun t => gap l2 (square t)) (Icc sHi p_s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro t _
        exact (hasDerivAt_gap_s l2 t).continuousAt.continuousWithinAt
      · intro t _
        exact (hasDerivAt_gap_s l2 t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hasDerivAt_gap_s l2 t).deriv]
        rw [interior_Icc] at ht
        have hrad_neg : radial t l2 < 0 :=
          lt_trans (radial_strictAnti_s hl2_pos hsHi_pos ht.1) hrad_sHi_l2
        nlinarith
    have hgap_s_l2_pos : 0 < gap l2 (square p_s) := by
      have := hmono ⟨le_refl sHi, le_of_lt hsgt⟩ ⟨le_of_lt hsgt, le_refl p_s⟩ (le_of_lt hsgt)
      linarith
    have hgap_s_l2_neg : gap l2 (square p_s) < 0 := by
      have := gap_strictAntiOn_lWide hsIcc hlIcc hl2Wide hl_lt_l2
      linarith [hgap]
    linarith
  have hsNarrowIcc : p_s ∈ Icc sLo sHi := ⟨hs_ge, hs_le⟩
  have hsNarrowMem : sNarrow.mem p_s := Box.mem_hull_of_Icc hsLoMem hsHiMem hsNarrowIcc
  have hL_Icc : L p_s ∈ Icc (659852651946710 / 10 ^ 14 : ℝ) (659852651946757 / 10 ^ 14 : ℝ) := by
    set klLo : ℝ := 659852651946710 / 10 ^ 14
    set klHi : ℝ := 659852651946757 / 10 ^ 14
    have hk_lo : k klLo p_s < 0 := cert_k_lo hsNarrowMem
    have hk_hi : 0 < k klHi p_s := cert_k_hi hsNarrowMem
    have hk_cont : ContinuousOn (fun x => k x p_s) (Icc klLo klHi) := by
      unfold k gaussian
      fun_prop
    have h0mem : (0 : ℝ) ∈ Icc (k klLo p_s) (k klHi p_s) := ⟨le_of_lt hk_lo, le_of_lt hk_hi⟩
    have hle_kl : klLo ≤ klHi := by norm_num [klLo, klHi]
    obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc hle_kl hk_cont h0mem
    have hsHi_lt : sHi ≤ 158 / 1000 := by norm_num [sHi]
    have hs_in : p_s ∈ Ioc 0 (158 / 1000 : ℝ) := ⟨hspos, le_trans hs_le hsHi_lt⟩
    have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num [klLo]) hrIcc.1
    have hr_eq : r = L p_s := ((hsoft.2 p_s hs_in).2.2.2 r hr_pos).mp hr0
    simpa [hr_eq] using hrIcc
  exact ⟨hsNarrowIcc, hL_Icc, tail_const_bound hs_ge⟩

end N11

theorem n11 : n11Spec := N11.n11_proof

end FivePointMonotone.Solutions.PhaseDiagram.Domain
