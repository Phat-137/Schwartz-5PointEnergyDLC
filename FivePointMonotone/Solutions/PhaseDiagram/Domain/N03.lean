import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import FivePointMonotone.Solutions.Riesz.RZ6
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FunProp
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# PD-N03: the diagonal critical root and its finite calibration

All finite checks below are reduced in the Lean kernel. External searches
supply rational slices, not mathematical assumptions.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone.PhaseDiagram.Domain
open Set
open scoped BigOperators

noncomputable section

namespace N03

/-! ## Corrected order-24 scalar tail

The quadratic geometric term has adjacent ratio `q*n/(n-2)`, not
`q*((n+1)/n)^2`. Writing `n=m+3` avoids natural subtractions.
-/

def tailBound (m : ℕ) : ℝ :=
  4 * (14367 / 100000 : ℝ) - 2 * (84 / 100 : ℝ) ^ (m + 2) -
    (2 * (23 / 100 : ℝ) / (10206 / 10000)) * (m + 2) * (84 / 100 : ℝ) ^ (m + 1) -
    (4 * (46 / 100 : ℝ)) * (m + 3) * (104 / 1000 : ℝ) ^ (m + 2) -
    ((198 / 1000 : ℝ) * (23 / 100) / (2 * (10206 / 10000 : ℝ) ^ 2)) *
      (m + 2) * (m + 1) * (84 / 100 : ℝ) ^ m

private lemma tail_terms_step (m : ℕ) (hm : 21 ≤ m) :
    (84 / 100 : ℝ) ^ (m + 3) ≤ (84 / 100 : ℝ) ^ (m + 2) ∧
    ((m : ℝ) + 3) * (84 / 100 : ℝ) ^ (m + 2) ≤
      ((m : ℝ) + 2) * (84 / 100 : ℝ) ^ (m + 1) ∧
    ((m : ℝ) + 4) * (104 / 1000 : ℝ) ^ (m + 3) ≤
      ((m : ℝ) + 3) * (104 / 1000 : ℝ) ^ (m + 2) ∧
    ((m : ℝ) + 3) * ((m : ℝ) + 2) * (84 / 100 : ℝ) ^ (m + 1) ≤
      ((m : ℝ) + 2) * ((m : ℝ) + 1) * (84 / 100 : ℝ) ^ m := by
  have hmr : (21 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : 0 ≤ (84 / 100 : ℝ) ^ m := by positivity
  have hq' : 0 ≤ (84 / 100 : ℝ) ^ (m + 1) := by positivity
  have hr : 0 ≤ (104 / 1000 : ℝ) ^ (m + 2) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_succ, pow_succ] using
      mul_le_of_le_one_right (by positivity : 0 ≤ (84 / 100 : ℝ) ^ (m + 2)) (by norm_num : (84 / 100 : ℝ) ≤ 1)
  · calc
      _ = (((m : ℝ) + 3) * (84 / 100)) * (84 / 100 : ℝ) ^ (m + 1) := by
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hq'
  · calc
      _ = (((m : ℝ) + 4) * (104 / 1000)) * (104 / 1000 : ℝ) ^ (m + 2) := by
        rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hr
  · calc
      _ = (((m : ℝ) + 2) * (84 / 100 : ℝ) ^ m) * (((m : ℝ) + 3) * (84 / 100)) := by
        rw [pow_succ]
        ring
      _ ≤ (((m : ℝ) + 2) * (84 / 100 : ℝ) ^ m) * ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

theorem tailBound_step (m : ℕ) (hm : 21 ≤ m) : tailBound m ≤ tailBound (m + 1) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := tail_terms_step m hm
  unfold tailBound
  push_cast
  simp only [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
  nlinarith only [h₀, h₁, h₂, h₃]

theorem order24_tail_positive : 0 < tailBound 21 := by
  norm_num [tailBound]

theorem corrected_tail_positive (m : ℕ) (hm : 21 ≤ m) : 0 < tailBound m := by
  induction m, hm using Nat.le_induction with
  | base => exact order24_tail_positive
  | succ m hm ih => exact ih.trans_le (tailBound_step m hm)

/-! ## Local reuse of the proved integer interval arithmetic -/

open FivePointMonotone.Solutions.Riesz.Certify

open FivePointMonotone.Solutions.Riesz.Certify
def expSmall (a : J) : J :=
  (J.sum (fun i => a.pow i / J.lit i.factorial) 29).grow 1 (a.ok && decide (a.upper ≤ S))
theorem expSmall_sound {a : J} {x : ℝ} (ha : Encl 0 a x) : Encl 0 (expSmall a) (Real.exp x) := by
  have ht : |(0 : ℝ)| ≤ 1 := by norm_num
  unfold expSmall
  have h := Encl.sum (t := 0) (f := fun i => a.pow i / J.lit i.factorial)
    (g := fun i => x^i / i.factorial) 29 fun i _ => (ha.pow ht i).div (Encl.num 0 _) ht
  apply h.grow
  intro _ hh
  obtain ⟨ho,hu⟩ := Bool.and_eq_true_iff.mp hh
  have hb : (a.upper : ℝ) ≤ S := by exact_mod_cast of_decide_eq_true hu
  have hx : |x| ≤ 1 := by
    have hv := (ha.abs_le ht ho).trans hb
    rw [abs_mul, abs_of_pos spos] at hv
    exact le_of_mul_le_mul_left (by simpa using hv) spos
  rw [abs_mul, abs_of_pos spos]
  apply (mul_le_mul_of_nonneg_left (Real.exp_bound hx (by decide : 0 < 29)) spos.le).trans
  have hp : |x|^29 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  norm_num [S, Nat.factorial]
  linarith only [hp]
def expFull (a : J) : J := (expSmall (a / J.lit 32)).pow 32
theorem expFull_sound {a : J} {x : ℝ} (ha : Encl 0 a x) : Encl 0 (expFull a) (Real.exp x) := by
  have ht : |(0 : ℝ)| ≤ 1 := by norm_num
  have h := (expSmall_sound (ha.div (Encl.lit 0 32) ht)).pow ht 32
  have he : Real.exp (x / (32 : ℝ)) ^ 32 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simpa only [expFull, Int.cast_ofNat, he] using h
private def literal (q : ℚ) : J :=
  if q.den = 1 then J.lit q.num else ⟨[q.num * S / q.den], 1, true⟩

private theorem literal_sound (q : ℚ) : Encl 0 (literal q) (q : ℝ) := by
  unfold literal
  split_ifs with h
  · have hq : (q : ℝ) = (q.num : ℝ) := by rw [Rat.cast_def, h]; simp
    rw [hq]
    exact Encl.lit 0 q.num
  · intro _
    have hd : (0 : ℤ) < q.den := by exact_mod_cast q.pos
    have hdr : (0 : ℝ) < q.den := by exact_mod_cast q.pos
    let v : ℤ := q.num * S / q.den
    have hlo : (q.den : ℝ) * (v : ℝ) ≤ ((q.num * S : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_self_le (x := q.num * S) hd.ne')
    have hhi := roundUp (x := q.num * S) hd
    change ((q.num * S : ℤ) : ℝ) ≤ ((v : ℝ) + 1) * q.den at hhi
    have he : (S : ℝ) * (q : ℝ) = ((q.num * S : ℤ) : ℝ) / (q.den : ℝ) := by
      rw [Rat.cast_def]
      push_cast
      ring
    simp only [value, zero_mul, add_zero, Int.cast_one]
    change |(S : ℝ) * (q : ℝ) - (v : ℝ)| ≤ 1
    rw [he, abs_le]
    have hl : (v : ℝ) ≤ ((q.num * S : ℤ) : ℝ) / (q.den : ℝ) :=
      (le_div_iff₀ hdr).mpr (by nlinarith only [hlo])
    have hu := (div_le_iff₀ hdr).mpr hhi
    constructor <;> linarith

private def box (lo hi : ℚ) : J :=
  (literal ((lo + hi) / 2)).grow (Int.ceil ((S : ℚ) * ((hi - lo) / 2))) true

private theorem box_sound (lo hi : ℚ) (x : ℝ) (hx : x ∈ Icc (lo : ℝ) (hi : ℝ)) :
    Encl 0 (box lo hi) x := by
  apply (literal_sound ((lo + hi) / 2)).grow
  intro _ _
  have hmid : |x - (((lo + hi) / 2 : ℚ) : ℝ)| ≤ (((hi - lo) / 2 : ℚ) : ℝ) := by
    push_cast
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hceil : (S : ℝ) * ((((hi - lo) / 2 : ℚ)) : ℝ) ≤
      (Int.ceil ((S : ℚ) * ((hi - lo) / 2)) : ℝ) := by
    exact_mod_cast (Int.le_ceil ((S : ℚ) * ((hi - lo) / 2)))
  rw [abs_mul, abs_of_pos spos]
  exact (mul_le_mul_of_nonneg_left hmid spos.le).trans hceil

/-! A small polynomial expression language keeps interval calculations and
mathematical formulas connected by a single structural soundness proof. -/

private inductive Expr where
  | const : ℚ → Expr
  | var : Fin 4 → Expr
  | add : Expr → Expr → Expr
  | neg : Expr → Expr
  | mul : Expr → Expr → Expr
  | pow : Expr → ℕ → Expr
  | exp : Expr → Expr

private instance (n : ℕ) : OfNat Expr n := ⟨Expr.const n⟩
private instance : Add Expr := ⟨Expr.add⟩
private instance : Neg Expr := ⟨Expr.neg⟩
private instance : Sub Expr := ⟨fun x y => x + -y⟩
private instance : Mul Expr := ⟨Expr.mul⟩
private instance : Pow Expr ℕ := ⟨Expr.pow⟩

private def Expr.real (xs : Fin 4 → ℝ) : Expr → ℝ
  | .const q => q
  | .var i => xs i
  | .add e f => e.real xs + f.real xs
  | .neg e => -e.real xs
  | .mul e f => e.real xs * f.real xs
  | .pow e n => (e.real xs) ^ n
  | .exp e => Real.exp (e.real xs)

@[simp] private theorem Expr.real_const (xs : Fin 4 → ℝ) (q : ℚ) :
    (Expr.const q).real xs = (q : ℝ) := rfl
@[simp] private theorem Expr.real_var (xs : Fin 4 → ℝ) (i : Fin 4) :
    (Expr.var i).real xs = xs i := rfl
@[simp] private theorem Expr.real_add (xs : Fin 4 → ℝ) (e f : Expr) :
    (e + f).real xs = e.real xs + f.real xs := rfl
@[simp] private theorem Expr.real_neg (xs : Fin 4 → ℝ) (e : Expr) :
    (-e).real xs = -e.real xs := rfl
@[simp] private theorem Expr.real_sub (xs : Fin 4 → ℝ) (e f : Expr) :
    (e - f).real xs = e.real xs - f.real xs := rfl
@[simp] private theorem Expr.real_mul (xs : Fin 4 → ℝ) (e f : Expr) :
    (e * f).real xs = e.real xs * f.real xs := rfl
@[simp] private theorem Expr.real_nat (xs : Fin 4 → ℝ) (n : ℕ) :
    (OfNat.ofNat n : Expr).real xs = (n : ℝ) := by
  change ((n : ℚ) : ℝ) = n
  simp

@[simp] private theorem Expr.real_0 (xs : Fin 4 → ℝ) :
    (0 : Expr).real xs = 0 := by
  change ((0 : ℚ) : ℝ) = 0
  norm_num
@[simp] private theorem Expr.real_1 (xs : Fin 4 → ℝ) :
    (1 : Expr).real xs = 1 := by
  change ((1 : ℚ) : ℝ) = 1
  norm_num
@[simp] private theorem Expr.real_2 (xs : Fin 4 → ℝ) :
    (2 : Expr).real xs = 2 := by
  change ((2 : ℚ) : ℝ) = 2
  norm_num
@[simp] private theorem Expr.real_3 (xs : Fin 4 → ℝ) :
    (3 : Expr).real xs = 3 := by
  change ((3 : ℚ) : ℝ) = 3
  norm_num
@[simp] private theorem Expr.real_4 (xs : Fin 4 → ℝ) :
    (4 : Expr).real xs = 4 := by
  change ((4 : ℚ) : ℝ) = 4
  norm_num
@[simp] private theorem Expr.real_6 (xs : Fin 4 → ℝ) :
    (6 : Expr).real xs = 6 := by
  change ((6 : ℚ) : ℝ) = 6
  norm_num

@[simp] private theorem Expr.real_exp (xs : Fin 4 → ℝ) (e : Expr) :
    e.exp.real xs = Real.exp (e.real xs) := rfl

@[simp] private theorem Expr.real_8 (xs : Fin 4 → ℝ) :
    (8 : Expr).real xs = 8 := by
  change ((8 : ℚ) : ℝ) = 8
  norm_num
@[simp] private theorem Expr.real_32 (xs : Fin 4 → ℝ) :
    (32 : Expr).real xs = 32 := by
  change ((32 : ℚ) : ℝ) = 32
  norm_num
@[simp] private theorem Expr.real_40 (xs : Fin 4 → ℝ) :
    (40 : Expr).real xs = 40 := by
  change ((40 : ℚ) : ℝ) = 40
  norm_num

@[simp] private theorem Expr.real_pow (xs : Fin 4 → ℝ) (e : Expr) (n : ℕ) :
    (e ^ n).real xs = e.real xs ^ n := rfl

private def Expr.interval (xs : Fin 4 → J) : Expr → J
  | .const q => literal q
  | .var i => xs i
  | .add e f => e.interval xs + f.interval xs
  | .neg e => -e.interval xs
  | .mul e f => e.interval xs * f.interval xs
  | .pow e n => (e.interval xs).pow n
  | .exp e => expFull (e.interval xs)

private theorem Expr.sound (e : Expr) (xs : Fin 4 → ℝ) (bs : Fin 4 → J)
    (hxs : ∀ i, Encl 0 (bs i) (xs i)) : Encl 0 (e.interval bs) (e.real xs) := by
  have ht : |(0 : ℝ)| ≤ 1 := by norm_num
  induction e with
  | const q => exact literal_sound q
  | var i => exact hxs i
  | add e f he hf => exact he.add hf
  | neg e he => exact he.neg
  | mul e f he hf => exact he.mul hf ht
  | pow e n he => exact he.pow ht n
  | exp e he => exact expFull_sound he

private def Expr.diff (i : Fin 4) : Expr → Expr
  | .const _ => 0
  | .var j => if j = i then 1 else 0
  | .add e f => e.diff i + f.diff i
  | .neg e => -e.diff i
  | .mul e f => e.diff i * f + e * f.diff i
  | .pow _ 0 => 0
  | .pow e (n + 1) => Expr.const (n + 1) * e ^ n * e.diff i
  | .exp e => e.exp * e.diff i

private def coord (xs : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) : Fin 4 → ℝ :=
  fun j => if j = i then t else xs j

private theorem coord_self (xs : Fin 4 → ℝ) (i : Fin 4) : coord xs i (xs i) = xs := by
  funext j
  simp only [coord]
  split_ifs with h
  · rw [h]
  · rfl

private theorem Expr.hasDerivAt (e : Expr) (xs : Fin 4 → ℝ) (i : Fin 4) :
    HasDerivAt (fun t => e.real (coord xs i t)) ((e.diff i).real xs) (xs i) := by
  induction e with
  | const q => simpa [Expr.real, Expr.diff] using hasDerivAt_const (xs i) (q : ℝ)
  | var j =>
    by_cases hj : j = i
    · subst j
      simpa [Expr.real, Expr.diff, coord] using hasDerivAt_id' (xs i)
    · simpa [Expr.real, Expr.diff, coord, hj] using hasDerivAt_const (xs i) (xs j)
  | add e f he hf => exact he.add hf
  | neg e he => exact he.neg
  | mul e f he hf =>
    convert he.mul hf using 1 <;>
      first | rfl | simp only [Expr.real, Expr.diff, coord_self]
  | pow e n he =>
    cases n with
    | zero => simpa [Expr.real, Expr.diff] using hasDerivAt_const (xs i) (1 : ℝ)
    | succ n =>
      convert he.pow (n + 1) using 1 <;>
        first | rfl | simp [Expr.real, Expr.diff, coord_self]
  | exp e he =>
    convert he.exp using 1 <;> first | rfl | simp [Expr.real, Expr.diff, coord_self]


private def Expr.sum (f : ℕ → Expr) : ℕ → Expr
  | 0 => 0
  | n + 1 => Expr.sum f n + f n

private theorem Expr.real_sum (xs : Fin 4 → ℝ) (f : ℕ → Expr) (n : ℕ) :
    (Expr.sum f n).real xs = ∑ j ∈ Finset.range n, (f j).real xs := by
  induction n with
  | zero => simp [Expr.sum]
  | succ n hn => simpa only [Expr.sum, Expr.real, Finset.sum_range_succ] using congrArg (fun t => t + (f n).real xs) hn

private def powerSumExpr (n : ℕ) (u v : Expr) : Expr :=
  Expr.sum (fun j => u ^ (n - 1 - j) * v ^ j) n

private theorem real_powerSumExpr (xs : Fin 4 → ℝ) (n : ℕ) (u v : Expr) :
    (powerSumExpr n u v).real xs = powerSum n (u.real xs) (v.real xs) := by
  unfold powerSumExpr powerSum
  rw [Expr.real_sum]
  apply Finset.sum_congr rfl
  intro j _
  rfl

private def betaExpr : Expr := .var 3 - 2 * (.var 0 + .var 1 - 2 * .var 2)

private def momentExpr (n : ℕ) (a b : Expr) : Expr :=
  2 * (1 - a) ^ n + 2 * (1 - b) ^ n + 4 * (1 + a * b) ^ n +
    (2 * a ^ 2) ^ n + (2 * b ^ 2) ^ n

private def kernelExpr (n : ℕ) (a b : Expr) : Expr :=
  a * powerSumExpr (n - 1) (1 - a) (1 - b) - (1 - b) ^ (n - 1) +
    2 * (a + b) * powerSumExpr n (2 * a ^ 2) (2 * b ^ 2)

private def coeffExpr (n : ℕ) : Expr :=
  momentExpr n (.var 0) (.var 1) - 6 - 3 * (Expr.const (1 / 2) ^ n) +
    betaExpr * Expr.const n * kernelExpr n (.var 0) (.var 1)

private theorem real_kernelExpr (xs : Fin 4 → ℝ) (n : ℕ) (a b : Expr) :
    (kernelExpr n a b).real xs = momentKernel n (a.real xs, b.real xs) := by
  simp [kernelExpr, momentKernel, real_powerSumExpr]

private theorem real_coeffExpr (xs : Fin 4 → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (coeffExpr n).real xs =
      coeff n (xs 0, xs 1) (xs 3 - 2 * (xs 0 + xs 1 - 2 * xs 2)) := by
  have hn0 : n ≠ 0 := by omega
  unfold coeffExpr
  simp only [Expr.real_add, Expr.real_mul, Expr.real_const, real_kernelExpr, Expr.real_var]
  unfold momentExpr betaExpr coeff shiftedMoment momentAt familyEnergy Foundation.depthEnergy endpoint
  simp [hn0]
  ring_nf
  norm_num [one_div]

private def values (a b s beta : ℝ) : Fin 4 → ℝ := ![a, b, s, beta]

private theorem coeff_derivative_a (n : ℕ) (hn : 1 ≤ n) (a b s beta : ℝ) :
    dA (fun q : Param => coeff n q (beta - 2 * (q.1 + q.2 - 2 * s))) (a, b) =
      ((coeffExpr n).diff 0).real (values a b s beta) := by
  have hh := (coeffExpr n).hasDerivAt (values a b s beta) 0
  have hfn : (fun t => (coeffExpr n).real (coord (values a b s beta) 0 t)) =
      fun t => coeff n (t, b) (beta - 2 * (t + b - 2 * s)) := by
    funext t
    rw [real_coeffExpr _ _ hn]
    simp [coord, values]
  rw [hfn] at hh
  exact hh.deriv

private theorem coeff_derivative_b (n : ℕ) (hn : 1 ≤ n) (a b s beta : ℝ) :
    dB (fun q : Param => coeff n q (beta - 2 * (q.1 + q.2 - 2 * s))) (a, b) =
      ((coeffExpr n).diff 1).real (values a b s beta) := by
  have hh := (coeffExpr n).hasDerivAt (values a b s beta) 1
  have hfn : (fun t => (coeffExpr n).real (coord (values a b s beta) 1 t)) =
      fun t => coeff n (a, t) (beta - 2 * (a + t - 2 * s)) := by
    funext t
    rw [real_coeffExpr _ _ hn]
    simp [coord, values]
  rw [hfn] at hh
  exact hh.deriv

private def sliceBoxes (la ha lb hb : ℚ) : Fin 4 → J :=
  ![box la ha, box lb hb,
    box (14367432065510 / 10^14) (14367432065513 / 10^14),
    box (197271094034 / 10^12) (197271094039 / 10^12)]

private theorem sliceBoxes_sound (la ha lb hb : ℚ) (a b s beta : ℝ)
    (ha' : a ∈ Icc (la : ℝ) (ha : ℝ)) (hb' : b ∈ Icc (lb : ℝ) (hb : ℝ))
    (hs : s ∈ Icc (14367432065510 / 10^14) (14367432065513 / 10^14))
    (hbeta : beta ∈ Icc (197271094034 / 10^12) (197271094039 / 10^12)) :
    ∀ j, Encl 0 (sliceBoxes la ha lb hb j) (values a b s beta j) := by
  intro j
  fin_cases j
  · exact box_sound la ha a ha'
  · exact box_sound lb hb b hb'
  · apply box_sound
    norm_num at *
    exact hs
  · apply box_sound
    norm_num at *
    exact hbeta


private def Expr.addSmart (e f : Expr) : Expr :=
  match e, f with
  | .const q, .const r => .const (q + r)
  | .const q, f => if q = 0 then f else e + f
  | e, .const q => if q = 0 then e else e + f
  | e, f => e + f

private def Expr.mulSmart (e f : Expr) : Expr :=
  match e, f with
  | .const q, .const r => .const (q * r)
  | .const q, f => if q = 0 then 0 else if q = 1 then f else e * f
  | e, .const q => if q = 0 then 0 else if q = 1 then e else e * f
  | e, f => e * f

private def Expr.negSmart (e : Expr) : Expr :=
  match e with
  | .const q => .const (-q)
  | e => -e

private def Expr.powSmart (e : Expr) (n : ℕ) : Expr :=
  match e with
  | .const q => .const (q ^ n)
  | e => if n = 0 then 1 else if n = 1 then e else e ^ n

private theorem Expr.real_addSmart (xs : Fin 4 → ℝ) (e f : Expr) :
    (e.addSmart f).real xs = e.real xs + f.real xs := by
  cases e <;> cases f <;> simp [Expr.addSmart, Expr.real] <;> split_ifs <;> simp_all [Expr.real]

private theorem Expr.real_mulSmart (xs : Fin 4 → ℝ) (e f : Expr) :
    (e.mulSmart f).real xs = e.real xs * f.real xs := by
  cases e <;> cases f <;> simp [Expr.mulSmart, Expr.real] <;> split_ifs <;> simp_all [Expr.real]

private theorem Expr.real_negSmart (xs : Fin 4 → ℝ) (e : Expr) :
    e.negSmart.real xs = -e.real xs := by
  cases e <;> simp [Expr.negSmart, Expr.real]

private theorem Expr.real_powSmart (xs : Fin 4 → ℝ) (e : Expr) (n : ℕ) :
    (e.powSmart n).real xs = e.real xs ^ n := by
  cases e <;> simp [Expr.powSmart, Expr.real] <;> split_ifs <;> simp_all [Expr.real]

private def Expr.simplify : Expr → Expr
  | .const q => .const q
  | .var i => .var i
  | .add e f => e.simplify.addSmart f.simplify
  | .neg e => e.simplify.negSmart
  | .mul e f => e.simplify.mulSmart f.simplify
  | .pow e n => e.simplify.powSmart n
  | .exp e => e.simplify.exp

@[simp] private theorem Expr.real_simplify (xs : Fin 4 → ℝ) (e : Expr) :
    e.simplify.real xs = e.real xs := by
  induction e <;> simp_all [Expr.simplify, Expr.real, Expr.real_addSmart,
    Expr.real_mulSmart, Expr.real_negSmart, Expr.real_powSmart]

private def derivativeCheck (la ha lb hb : ℚ) (n : ℕ) : Bool :=
  (((coeffExpr n).diff 0).simplify.interval (sliceBoxes la ha lb hb)).pos &&
    (((coeffExpr n).diff 1).simplify.interval (sliceBoxes la ha lb hb)).pos

private theorem derivativeCheck_sound (la ha lb hb : ℚ) (n : ℕ) (hn : 1 ≤ n)
    (a b s beta : ℝ)
    (ha' : a ∈ Icc (la : ℝ) (ha : ℝ)) (hb' : b ∈ Icc (lb : ℝ) (hb : ℝ))
    (hs : s ∈ Icc (14367432065510 / 10^14) (14367432065513 / 10^14))
    (hbeta : beta ∈ Icc (197271094034 / 10^12) (197271094039 / 10^12))
    (hcheck : derivativeCheck la ha lb hb n = true) :
    0 < dA (fun q : Param => coeff n q (beta - 2 * (q.1 + q.2 - 2 * s))) (a, b) ∧
      0 < dB (fun q : Param => coeff n q (beta - 2 * (q.1 + q.2 - 2 * s))) (a, b) := by
  obtain ⟨hA, hB⟩ := Bool.and_eq_true_iff.mp hcheck
  rw [coeff_derivative_a n hn, coeff_derivative_b n hn]
  have hv := sliceBoxes_sound la ha lb hb a b s beta ha' hb' hs hbeta
  have haPos := ((coeffExpr n).diff 0).simplify.sound _ _ hv |>.positive (by norm_num) hA
  have hbPos := ((coeffExpr n).diff 1).simplify.sound _ _ hv |>.positive (by norm_num) hB
  simpa only [Expr.real_simplify] using And.intro haPos hbPos


private inductive Cover where
  | leaf : Cover
  | split : Bool → ℚ → Cover → Cover → Cover

private def Cover.check (loA hiA loB hiB : ℚ) : Cover → Bool
  | .leaf => (List.range 30).all (fun j => derivativeCheck loA hiA loB hiB (j + 2))
  | .split true m l r => l.check loA m loB hiB && r.check m hiA loB hiB
  | .split false m l r => l.check loA hiA loB m && r.check loA hiA m hiB

private def bGrid : ℕ → ℚ → ℚ → Cover
  | 0, _, _ => .split true (14733716032755 / 10^14) .leaf .leaf
  | n + 1, lo, hi => .split false ((lo + hi) / 2)
      (bGrid n lo ((lo + hi) / 2)) (bGrid n ((lo + hi) / 2) hi)

/-- Four of the shipped 28 leaves are split once more in the first
coordinate for this independently checked interval implementation. -/
private def depthCover : Cover :=
  bGrid 4 (14367432065510 / 10^14) (23 / 100)

private def firstSliceCheck : Bool :=
  (List.range 22).all (fun j => derivativeCheck (14367432065510 / 10^14) (14733716032755 / 10^14)
    (14367432065510 / 10^14) (14906967561415625 / 10^17) (j + 2))


private theorem Cover.sound (tree : Cover) (loA hiA loB hiB : ℚ)
    (hcheck : tree.check loA hiA loB hiB = true)
    (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 31) (a b s beta : ℝ)
    (ha : a ∈ Icc (loA : ℝ) (hiA : ℝ)) (hb : b ∈ Icc (loB : ℝ) (hiB : ℝ))
    (hs : s ∈ Icc (14367432065510 / 10^14) (14367432065513 / 10^14))
    (hbeta : beta ∈ Icc (197271094034 / 10^12) (197271094039 / 10^12)) :
    0 < dA (fun q : Param => coeff n q (beta - 2 * (q.1 + q.2 - 2 * s))) (a, b) ∧
      0 < dB (fun q : Param => coeff n q (beta - 2 * (q.1 + q.2 - 2 * s))) (a, b) := by
  induction tree generalizing loA hiA loB hiB with
  | leaf =>
    have hj : n - 2 ∈ List.range 30 := List.mem_range.mpr (by omega)
    have hh := List.all_eq_true.mp hcheck (n - 2) hj
    have hnid : n - 2 + 2 = n := by omega
    rw [hnid] at hh
    exact derivativeCheck_sound _ _ _ _ n (by omega) a b s beta ha hb hs hbeta hh
  | split dim mid l r ihl ihr =>
    cases dim with
    | false =>
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hcheck
      by_cases h : b ≤ (mid : ℝ)
      · exact ihl _ _ _ _ hl ha ⟨hb.1, h⟩
      · exact ihr _ _ _ _ hr ha ⟨(le_of_not_ge h), hb.2⟩
    | true =>
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hcheck
      by_cases h : a ≤ (mid : ℝ)
      · exact ihl _ _ _ _ hl ⟨ha.1, h⟩ hb
      · exact ihr _ _ _ _ hr ⟨(le_of_not_ge h), ha.2⟩ hb

/-! ## Entire root equations and the compact root-graph argument -/
open FivePointMonotone.PhaseDiagram.Domain
def kS (s l : ℝ) : ℝ :=
  l*(2-l*s)*Real.exp (-l*s)+(4+40*l*s^2+32*l^2*s^4)*Real.exp (l*(2*s^2-1))
def kL (s l : ℝ) : ℝ :=
  s*(2-l*s)*Real.exp (-l*s)+4*s*(2*s^2+(2*s^2-1)*(1+2*l*s^2))*Real.exp (l*(2*s^2-1))
def gValue (s l : ℝ) : ℝ :=
  4*Real.exp (-l*s)+4*Real.exp (l*s^2)+2*Real.exp (l*(2*s^2-1))-
    6-3*Real.exp (-l/2)-Real.exp (-l)
def gS (s l : ℝ) : ℝ :=
  l*(-4*Real.exp (-l*s)+8*s*Real.exp (l*s^2)+8*s*Real.exp (l*(2*s^2-1)))
def gL (s l : ℝ) : ℝ :=
  -4*s*Real.exp (-l*s)+4*s^2*Real.exp (l*s^2)+2*(2*s^2-1)*Real.exp (l*(2*s^2-1))+
    (3/2)*Real.exp (-l/2)+Real.exp (-l)
theorem gap_square_eq (s l : ℝ) : gap l (square s) = gValue s l := by
  unfold gap energyAt familyEnergy FivePointMonotone.Foundation.depthEnergy
      square endpoint gaussian gValue
  simp only [mul_zero, mul_neg]
  ring_nf
  simp only [Real.exp_zero]
  ring
theorem hasDerivAt_kS (s l : ℝ) : HasDerivAt (fun t => k l t) (kS s l) s := by
  have ht := hasDerivAt_id' s
  have h1 := ((ht.const_mul l).sub_const 1).mul ((ht.const_mul (-l)).exp)
  have h2 := ((ht.const_mul 4).mul (((ht.pow 2).const_mul (2*l)).const_add 1)).mul
    ((((ht.pow 2).const_mul 2).sub_const 1).const_mul l).exp
  convert h1.add h2 using 1
  · funext t
    simp only [k, gaussian, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring_nf
  · unfold kS
    simp only [Pi.mul_apply, Pi.pow_apply]
    ring_nf
theorem hasDerivAt_kL (s l : ℝ) : HasDerivAt (fun t => k t s) (kL s l) l := by
  have ht := hasDerivAt_id' l
  have h1 := ((ht.mul_const s).sub_const 1).mul ((ht.mul_const (-s)).exp)
  have h2 := ((((ht.const_mul 2).mul_const (s^2)).const_add 1).const_mul (4*s)).mul
    (ht.mul_const (2*s^2-1)).exp
  convert h1.add h2 using 1
  · funext t
    simp only [k, gaussian, Pi.add_apply, Pi.mul_apply]
  · unfold kL
    ring_nf
theorem hasDerivAt_gS (s l : ℝ) : HasDerivAt (fun t => gap l (square t)) (gS s l) s := by
  have ht := hasDerivAt_id' s
  have h1 := ((ht.const_mul (-l)).exp).const_mul 4
  have h2 := ((ht.pow 2).const_mul l).exp.const_mul 4
  have h3 := ((((ht.pow 2).const_mul 2).sub_const 1).const_mul l).exp.const_mul 2
  have hh := (((h1.add h2).add h3).sub_const 6).sub_const (3*Real.exp (-l/2)+Real.exp (-l))
  convert hh using 1
  · funext t
    rw [gap_square_eq]; simp only [gValue, Pi.add_apply, Pi.pow_apply]; ring
  · unfold gS
    simp only [Pi.pow_apply]
    ring_nf
theorem hasDerivAt_gL (s l : ℝ) : HasDerivAt (fun t => gap t (square s)) (gL s l) l := by
  have ht := hasDerivAt_id' l
  have h1 := ((ht.mul_const (-s)).exp).const_mul 4
  have h2 := (ht.mul_const (s^2)).exp.const_mul 4
  have h3 := (ht.mul_const (2*s^2-1)).exp.const_mul 2
  have h4 := (ht.mul_const (- (1/2 : ℝ))).exp.const_mul 3
  have h5 := ht.neg.exp
  have hh := ((((h1.add h2).add h3).sub_const 6).sub h4).sub h5
  convert hh using 1
  · funext t
    rw [gap_square_eq]; simp only [gValue, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring_nf
  · unfold gL
    simp only [Pi.neg_apply]
    ring_nf
theorem boundaryBeta_square (s l : ℝ) : boundaryBeta (square s) l = -gL s l / (l*kL s l) := by
  have hk : (fun x => kernel x (square s)) = fun x => k x s := by
    funext x
    simp [kernel, square]
  rw [boundaryBeta, hk, (hasDerivAt_gL s l).deriv, (hasDerivAt_kL s l).deriv]

private theorem lower_increment {f D : ℝ → ℝ} {a b C x y : ℝ}
    (hd : ∀ z, HasDerivAt f (D z) z) (hb : ∀ z ∈ Icc a b, C ≤ D z)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    C * (y - x) ≤ f y - f x :=
  (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z).deriv.symm ▸ hb z (interior_subset hz))
    x hx y hy hxy

private theorem upper_increment {f D : ℝ → ℝ} {a b C x y : ℝ}
    (hd : ∀ z, HasDerivAt f (D z) z) (hb : ∀ z ∈ Icc a b, D z ≤ C)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    f y - f x ≤ C * (y - x) :=
  (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z).deriv.symm ▸ hb z (interior_subset hz))
    x hx y hy hxy

private theorem abs_increment {f D : ℝ → ℝ} {a b C x y : ℝ}
    (hd : ∀ z, HasDerivAt f (D z) z) (hb : ∀ z ∈ Icc a b, |D z| ≤ C)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ C * |x-y| := by
  wlog hxy : x ≤ y generalizing x y
  · simpa only [abs_sub_comm (f x) (f y), abs_sub_comm x y] using this hy hx (le_of_not_ge hxy)
  have hu := upper_increment hd (fun z hz => (abs_le.mp (hb z hz)).2) hx hy hxy
  have hl := lower_increment hd (fun z hz => (abs_le.mp (hb z hz)).1) hx hy hxy
  rw [abs_of_nonpos (sub_nonpos.mpr hxy), abs_le]
  constructor <;> linarith

private theorem abs_increment_lower {f D : ℝ → ℝ} {a b C x y : ℝ}
    (hd : ∀ z, HasDerivAt f (D z) z) (hb : ∀ z ∈ Icc a b, C ≤ D z)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    C * |x-y| ≤ |f x - f y| := by
  wlog hxy : x ≤ y generalizing x y
  · simpa only [abs_sub_comm (f x) (f y), abs_sub_comm x y] using this hy hx (le_of_not_ge hxy)
  have hl := lower_increment hd hb hx hy hxy
  rw [abs_of_nonpos (sub_nonpos.mpr hxy), abs_sub_comm (f x) (f y)]
  exact (by linarith only [hl] : C * -(x-y) ≤ f y - f x).trans (le_abs_self _)

theorem root_pair_increments {a b c d : ℝ} (F G Fs Fl Gs Gl : ℝ → ℝ → ℝ)
    (hFs : ∀ s l, HasDerivAt (fun x => F x l) (Fs s l) s)
    (hFl : ∀ s l, HasDerivAt (fun x => F s x) (Fl s l) l)
    (hGs : ∀ s l, HasDerivAt (fun x => G x l) (Gs s l) s)
    (hGl : ∀ s l, HasDerivAt (fun x => G s x) (Gl s l) l)
    (bFs : ∀ s ∈ Icc a b, ∀ l ∈ Icc c d, 5/2 ≤ Fs s l)
    (bFl : ∀ s ∈ Icc a b, ∀ l ∈ Icc c d, |Fl s l| ≤ 3/50)
    (bGs : ∀ s ∈ Icc a b, ∀ l ∈ Icc c d, |Gs s l| ≤ 11/10)
    (bGl : ∀ s ∈ Icc a b, ∀ l ∈ Icc c d, Gl s l ≤ -(7/100))
    {s t l m : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hl : l ∈ Icc c d) (hm : m ∈ Icc c d) (hsl : F s l = 0) (htm : F t m = 0) :
    |s-t| ≤ (1/40)*|l-m| ∧ (l < m → G t m < G s l) := by
  have hx := abs_increment_lower (fun x => hFs x l) (fun x hx => bFs x hx l hl) hs ht
  have hy := abs_increment (hFl t) (bFl t ht) hl hm
  rw [hsl, zero_sub, abs_neg] at hx
  rw [htm, sub_zero] at hy
  have hLip : |s-t| ≤ (1/40)*|l-m| := by
    linarith only [hx, hy, abs_nonneg (l-m)]
  refine ⟨hLip, fun hlt => ?_⟩
  have hgx := abs_increment (fun x => hGs x m) (fun x hx => bGs x hx m hm) hs ht
  have hgy := upper_increment (hGl s) (bGl s hs) hl hm hlt.le
  have hh := (neg_le_abs (G s m - G t m)).trans hgx
  rw [abs_of_nonpos (sub_nonpos.mpr hlt.le)] at hLip
  linarith only [hLip, hh, hgy, hlt]

theorem strictMonoOn_of_twoPointLower {a b C : ℝ} {f D : ℝ → ℝ}
    (hd : ∀ z, HasDerivAt f (D z) z) (hC : 0 < C) (hb : ∀ z ∈ Icc a b, C ≤ D z) :
    StrictMonoOn f (Icc a b) := by
  intro x hx y hy hxy
  exact sub_pos.mp ((mul_pos hC (sub_pos.mpr hxy)).trans_le (lower_increment hd hb hx hy hxy.le))

theorem rectangular_root {a b c d : ℝ} {L : NNReal} (hab : a ≤ b) (hcd : c ≤ d)
    (F G : ℝ → ℝ → ℝ)
    (hF : ∀ l ∈ Icc c d, ContinuousOn (fun s => F s l) (Icc a b))
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc a b ×ˢ Icc c d))
    (hFmono : ∀ l ∈ Icc c d, StrictMonoOn (fun s => F s l) (Icc a b))
    (hFends : ∀ l ∈ Icc c d, F a l < 0 ∧ 0 < F b l)
    (hLip : ∀ {s t l m}, s ∈ Icc a b → t ∈ Icc a b → l ∈ Icc c d → m ∈ Icc c d →
      F s l = 0 → F t m = 0 → |s - t| ≤ (L : ℝ) * |l - m|)
    (hGanti : ∀ {s t l m}, s ∈ Icc a b → t ∈ Icc a b → l ∈ Icc c d → m ∈ Icc c d →
      F s l = 0 → F t m = 0 → l < m → G t m < G s l)
    (hGc : ∀ s ∈ Icc a b, F s c = 0 → 0 < G s c)
    (hGd : ∀ s ∈ Icc a b, F s d = 0 → G s d < 0) :
    ∃! p : ℝ × ℝ, p.1 ∈ Icc a b ∧ p.2 ∈ Icc c d ∧ F p.1 p.2 = 0 ∧ G p.1 p.2 = 0 := by
  classical
  have hRoots (l : ℝ) (hl : l ∈ Icc c d) : ∃ s ∈ Icc a b, F s l = 0 :=
    intermediate_value_Icc hab (hF l hl) ⟨(hFends l hl).1.le, (hFends l hl).2.le⟩
  let root (l : ℝ) : ℝ := if h : l ∈ Icc c d then (hRoots l h).choose else a
  have root_spec (l : ℝ) (hl : l ∈ Icc c d) :
      root l ∈ Icc a b ∧ F (root l) l = 0 := by
    simpa only [root, dite_eq_left hl] using (hRoots l hl).choose_spec
  have hrootCont : ContinuousOn root (Icc c d) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply LipschitzWith.continuous (K := L)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Set.domRestrict_apply, Subtype.dist_eq, Real.dist_eq] using
      hLip (root_spec x x.property).1 (root_spec y y.property).1 x.property y.property
        (root_spec x x.property).2 (root_spec y y.property).2
  have hprofile : ContinuousOn (fun l => G (root l) l) (Icc c d) :=
    hG.comp (hrootCont.prodMk continuousOn_id) (fun l hl => ⟨(root_spec l hl).1, hl⟩)
  have hc : c ∈ Icc c d := ⟨le_rfl, hcd⟩
  have hd : d ∈ Icc c d := ⟨hcd, le_rfl⟩
  obtain ⟨l, hl, hzero⟩ := intermediate_value_Icc' hcd hprofile
    (show (0 : ℝ) ∈ Icc (G (root d) d) (G (root c) c) from
      ⟨(hGd (root d) (root_spec d hd).1 (root_spec d hd).2).le,
        (hGc (root c) (root_spec c hc).1 (root_spec c hc).2).le⟩)
  refine ⟨(root l, l), ⟨(root_spec l hl).1, hl, (root_spec l hl).2, hzero⟩, ?_⟩
  rintro ⟨t,m⟩ ⟨ht, hm, hFm, hGm⟩
  have heq : m = l := by
    rcases lt_trichotomy m l with hlt | h | hlt
    · have hh := hGanti ht (root_spec l hl).1 hm hl hFm (root_spec l hl).2 hlt
      exact False.elim (hh.ne (hzero.trans hGm.symm))
    · exact h
    · have hh := hGanti (root_spec l hl).1 ht hl hm (root_spec l hl).2 hFm hlt
      exact False.elim (hh.ne (hGm.trans hzero.symm))
  subst m
  have hfirst : t = root l :=
    (hFmono l hl).injOn ht (root_spec l hl).1 (hFm.trans (root_spec l hl).2.symm)
  exact Prod.ext hfirst rfl

/-! ## Root-rectangle interval formulas -/

private def Sx : Expr := .var 0
private def Lx : Expr := .var 1
private def rootKExpr : Expr :=
  (Lx * Sx - 1) * (-Lx * Sx).exp +
    4 * Sx * (1 + 2 * Lx * Sx ^ 2) * (Lx * (2 * Sx ^ 2 - 1)).exp
private def rootGExpr : Expr :=
  4 * (-Lx * Sx).exp + 4 * (Lx * Sx ^ 2).exp + 2 * (Lx * (2 * Sx ^ 2 - 1)).exp -
    6 - 3 * (-Lx * Expr.const (1 / 2)).exp - (-Lx).exp
private def rootKSExpr : Expr :=
  Lx * (2 - Lx * Sx) * (-Lx * Sx).exp +
    (4 + 40 * Lx * Sx ^ 2 + 32 * Lx ^ 2 * Sx ^ 4) * (Lx * (2 * Sx ^ 2 - 1)).exp
private def rootKLExpr : Expr :=
  Sx * (2 - Lx * Sx) * (-Lx * Sx).exp +
    4 * Sx * (2 * Sx ^ 2 + (2 * Sx ^ 2 - 1) * (1 + 2 * Lx * Sx ^ 2)) *
      (Lx * (2 * Sx ^ 2 - 1)).exp
private def rootGSExpr : Expr :=
  Lx * (-4 * (-Lx * Sx).exp + 8 * Sx * (Lx * Sx ^ 2).exp +
    8 * Sx * (Lx * (2 * Sx ^ 2 - 1)).exp)
private def rootGLExpr : Expr :=
  -4 * Sx * (-Lx * Sx).exp + 4 * Sx ^ 2 * (Lx * Sx ^ 2).exp +
    2 * (2 * Sx ^ 2 - 1) * (Lx * (2 * Sx ^ 2 - 1)).exp +
    Expr.const (3 / 2) * (-Lx * Expr.const (1 / 2)).exp + (-Lx).exp

private def rootValues (s l : ℝ) : Fin 4 → ℝ := ![s, l, 0, 0]
private def rootBoxes (sl sh ll lh : ℚ) : Fin 4 → J :=
  ![box sl sh, box ll lh, literal 0, literal 0]

private theorem root_formulas (s l : ℝ) :
    rootKExpr.real (rootValues s l) = k l s ∧
    rootGExpr.real (rootValues s l) = gValue s l ∧
    rootKSExpr.real (rootValues s l) = kS s l ∧
    rootKLExpr.real (rootValues s l) = kL s l ∧
    rootGSExpr.real (rootValues s l) = gS s l ∧
    rootGLExpr.real (rootValues s l) = gL s l := by
  have real_num (n : ℕ) : (Expr.const (n : ℚ)).real (rootValues s l) = (n : ℝ) := by simp
  simp only [rootKExpr, rootGExpr, rootKSExpr, rootKLExpr, rootGSExpr, rootGLExpr,
    Sx, Lx, rootValues, Expr.real_add, Expr.real_sub, Expr.real_neg, Expr.real_mul,
    Expr.real_pow, Expr.real_exp, Expr.real_var, Expr.real_const,
    Matrix.cons_val_zero, Matrix.cons_val_one, Expr.real_1, Expr.real_2, Expr.real_3,
    Expr.real_4, Expr.real_6, Expr.real_8, Expr.real_32, Expr.real_40]
  norm_num [k, gaussian, kS, kL, gValue, gS, gL]
  ring_nf

private theorem rootBoxes_sound (sl sh ll lh : ℚ) (s l : ℝ)
    (hs : s ∈ Icc (sl : ℝ) (sh : ℝ)) (hl : l ∈ Icc (ll : ℝ) (lh : ℝ)) :
    ∀ j, Encl 0 (rootBoxes sl sh ll lh j) (rootValues s l j) := by
  intro j
  fin_cases j
  · exact box_sound sl sh s hs
  · exact box_sound ll lh l hl
  · exact literal_sound 0
  · exact literal_sound 0

private theorem root_positive (e : Expr) (sl sh ll lh : ℚ) (s l : ℝ)
    (hs : s ∈ Icc (sl : ℝ) (sh : ℝ)) (hl : l ∈ Icc (ll : ℝ) (lh : ℝ))
    (h : (e.interval (rootBoxes sl sh ll lh)).pos = true) : 0 < e.real (rootValues s l) :=
  (e.sound _ _ (rootBoxes_sound sl sh ll lh s l hs hl)).positive (by norm_num) h

@[simp] private theorem real_rootK (s l : ℝ) : rootKExpr.real (rootValues s l) = k l s := (root_formulas s l).1
@[simp] private theorem real_rootG (s l : ℝ) : rootGExpr.real (rootValues s l) = gValue s l := (root_formulas s l).2.1
@[simp] private theorem real_rootKS (s l : ℝ) : rootKSExpr.real (rootValues s l) = kS s l := (root_formulas s l).2.2.1
@[simp] private theorem real_rootKL (s l : ℝ) : rootKLExpr.real (rootValues s l) = kL s l := (root_formulas s l).2.2.2.1
@[simp] private theorem real_rootGS (s l : ℝ) : rootGSExpr.real (rootValues s l) = gS s l := (root_formulas s l).2.2.2.2.1
@[simp] private theorem real_rootGL (s l : ℝ) : rootGLExpr.real (rootValues s l) = gL s l := (root_formulas s l).2.2.2.2.2

private def rootCheck (e : Expr) (sl sh ll lh : ℚ) : Bool :=
  (e.simplify.interval (rootBoxes sl sh ll lh)).pos

private theorem rootCheck_sound (e : Expr) (sl sh ll lh : ℚ) (s l : ℝ)
    (hs : s ∈ Icc (sl : ℝ) (sh : ℝ)) (hl : l ∈ Icc (ll : ℝ) (lh : ℝ))
    (h : rootCheck e sl sh ll lh = true) : 0 < e.real (rootValues s l) := by
  simpa only [Expr.real_simplify] using root_positive e.simplify sl sh ll lh s l hs hl h

private def sLow : ℚ := 14367432065510 / 10^14
private def sHigh : ℚ := 14367432065513 / 10^14
private def lLow : ℚ := 69422312794580 / 10^13
private def lHigh : ℚ := 69422312794585 / 10^13
private def betaI : J :=
  let rb := rootBoxes sLow sHigh lLow lHigh;
  -(rootGLExpr.simplify.interval rb) /
    (Lx.interval rb * rootKLExpr.simplify.interval rb)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem root_numerics :
    (rootCheck (rootKSExpr - Expr.const (5 / 2)) sLow sHigh lLow lHigh = true) ∧
    (rootCheck (rootKLExpr + Expr.const (3 / 50)) sLow sHigh lLow lHigh = true) ∧
    (rootCheck (Expr.const (3 / 50) - rootKLExpr) sLow sHigh lLow lHigh = true) ∧
    (rootCheck (rootGSExpr + Expr.const (11 / 10)) sLow sHigh lLow lHigh = true) ∧
    (rootCheck (Expr.const (11 / 10) - rootGSExpr) sLow sHigh lLow lHigh = true) ∧
    (rootCheck (-Expr.const (7 / 100) - rootGLExpr) sLow sHigh lLow lHigh = true) ∧
    (rootCheck (-rootKExpr) sLow sLow lLow lHigh = true) ∧
    (rootCheck rootKExpr sHigh sHigh lLow lHigh = true) ∧
    (rootCheck (-rootKExpr) (1436743206551200 / 10^16) (1436743206551200 / 10^16) lLow lLow = true) ∧
    (rootCheck rootKExpr (1436743206551203 / 10^16) (1436743206551203 / 10^16) lLow lLow = true) ∧
    (rootCheck rootGExpr (1436743206551200 / 10^16) (1436743206551203 / 10^16) lLow lLow = true) ∧
    (rootCheck (-rootKExpr) (1436743206551098 / 10^16) (1436743206551098 / 10^16) lHigh lHigh = true) ∧
    (rootCheck rootKExpr (1436743206551102 / 10^16) (1436743206551102 / 10^16) lHigh lHigh = true) ∧
    (rootCheck (-rootGExpr) (1436743206551098 / 10^16) (1436743206551102 / 10^16) lHigh lHigh = true) ∧
    ((betaI - literal (197271094034 / 10^12)).pos = true) ∧
    ((literal (197271094039 / 10^12) - betaI).pos = true) := by
  decide +kernel

/-! ## Numerical root and beta assembly -/

theorem diagonal_root_of_bounds
    (bounds : ∀ s ∈ Icc (14367432065510/10^14 : ℝ) (14367432065513/10^14),
      ∀ l ∈ Icc (69422312794580/10^13 : ℝ) (69422312794585/10^13),
      5/2 ≤ kS s l ∧ |kL s l| ≤ 3/50 ∧ |gS s l| ≤ 11/10 ∧ gL s l ≤ -(7/100))
    (ends : ∀ l ∈ Icc (69422312794580/10^13 : ℝ) (69422312794585/10^13),
      k l (14367432065510/10^14) < 0 ∧ 0 < k l (14367432065513/10^14))
    (k00 : k (69422312794580/10^13) (1436743206551200/10^16) < 0)
    (k01 : 0 < k (69422312794580/10^13) (1436743206551203/10^16))
    (g0 : ∀ s ∈ Icc (1436743206551200/10^16 : ℝ) (1436743206551203/10^16),
      0 < gap (69422312794580/10^13) (square s))
    (k10 : k (69422312794585/10^13) (1436743206551098/10^16) < 0)
    (k11 : 0 < k (69422312794585/10^13) (1436743206551102/10^16))
    (g1 : ∀ s ∈ Icc (1436743206551098/10^16 : ℝ) (1436743206551102/10^16),
      gap (69422312794585/10^13) (square s) < 0) :
    ∃! q : Param, diagonalCritical q.1 q.2 := by
  let a : ℝ := 14367432065510/10^14
  let b : ℝ := 14367432065513/10^14
  let c : ℝ := 69422312794580/10^13
  let d : ℝ := 69422312794585/10^13
  let F := fun s l => k l s
  let G := fun s l => gap l (square s)
  have hFmono : ∀ l ∈ Icc c d, StrictMonoOn (fun s => F s l) (Icc a b) :=
    fun l hl => strictMonoOn_of_twoPointLower (fun s => hasDerivAt_kS s l)
      (by norm_num) (fun s hs => (bounds s hs l hl).1)
  have hGcont : Continuous (fun p : Param => G p.1 p.2) := by
    dsimp only [G]
    simp_rw [gap_square_eq]
    unfold gValue
    fun_prop
  have increments {s t l m : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
      (hl : l ∈ Icc c d) (hm : m ∈ Icc c d) (hsl : F s l = 0) (htm : F t m = 0) :=
    root_pair_increments F G kS kL gS gL hasDerivAt_kS hasDerivAt_kL
      hasDerivAt_gS hasDerivAt_gL (fun x hx y hy => (bounds x hx y hy).1)
      (fun x hx y hy => (bounds x hx y hy).2.1) (fun x hx y hy => (bounds x hx y hy).2.2.1)
      (fun x hx y hy => (bounds x hx y hy).2.2.2) hs ht hl hm hsl htm
  have bracket {s x y l : ℝ} (hs : s ∈ Icc a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
      (hl : l ∈ Icc c d) (hzero : F s l = 0) (hneg : F x l < 0) (hpos : 0 < F y l) :
      s ∈ Icc x y := by
    constructor
    · by_contra! hh
      have hh' := hFmono l hl hs hx hh
      change F s l < F x l at hh'
      linarith only [hzero, hneg, hh']
    · by_contra! hh
      have hh' := hFmono l hl hy hs hh
      change F y l < F s l at hh'
      linarith only [hzero, hpos, hh']
  change ∃! q : Param, q.1 ∈ Icc a b ∧ q.2 ∈ Icc c d ∧ F q.1 q.2 = 0 ∧ G q.1 q.2 = 0
  refine rectangular_root (L := (1/40 : NNReal))
    (by norm_num [a,b]) (by norm_num [c,d]) F G
    (fun l _ s _ => (hasDerivAt_kS s l).continuousAt.continuousWithinAt)
    hGcont.continuousOn hFmono ends ?_ ?_ ?_ ?_
  · intro s t l m hs ht hl hm hsl htm
    change |s-t| ≤ (1/40 : ℝ) * |l-m|
    exact (increments hs ht hl hm hsl htm).1
  · intro s t l m hs ht hl hm hsl htm
    exact (increments hs ht hl hm hsl htm).2
  · intro s hs hzero
    exact g0 s (bracket hs (by norm_num [a,b]) (by norm_num [a,b])
      (by norm_num [c,d]) hzero k00 k01)
  · intro s hs hzero
    exact g1 s (bracket hs (by norm_num [a,b]) (by norm_num [a,b])
      (by norm_num [c,d]) hzero k10 k11)
theorem diagonal_root_unique : ∃! q : Param, diagonalCritical q.1 q.2 := by
  apply diagonal_root_of_bounds
  · intro s hs l hl
    have hs' : s ∈ Icc (sLow : ℝ) (sHigh : ℝ) := by simpa [sLow,sHigh] using hs
    have hl' : l ∈ Icc (lLow : ℝ) (lHigh : ℝ) := by simpa [lLow,lHigh] using hl
    have h0 := rootCheck_sound (rootKSExpr - Expr.const (5 / 2)) sLow sHigh lLow lHigh s l hs' hl' root_numerics.1
    have h1 := rootCheck_sound (rootKLExpr + Expr.const (3 / 50)) sLow sHigh lLow lHigh s l hs' hl' root_numerics.2.1
    have h2 := rootCheck_sound (Expr.const (3 / 50) - rootKLExpr) sLow sHigh lLow lHigh s l hs' hl' root_numerics.2.2.1
    have h3 := rootCheck_sound (rootGSExpr + Expr.const (11 / 10)) sLow sHigh lLow lHigh s l hs' hl' root_numerics.2.2.2.1
    have h4 := rootCheck_sound (Expr.const (11 / 10) - rootGSExpr) sLow sHigh lLow lHigh s l hs' hl' root_numerics.2.2.2.2.1
    have h5 := rootCheck_sound (-Expr.const (7 / 100) - rootGLExpr) sLow sHigh lLow lHigh s l hs' hl' root_numerics.2.2.2.2.2.1
    simp only [Expr.real_sub, Expr.real_add, Expr.real_neg, Expr.real_const,
      real_rootKS, real_rootKL, real_rootGS, real_rootGL] at h0 h1 h2 h3 h4 h5
    norm_num at h0 h1 h2 h3 h4 h5
    exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩
  · intro l hl
    have hl' : l ∈ Icc (lLow : ℝ) (lHigh : ℝ) := by simpa [lLow,lHigh] using hl
    have hlo := rootCheck_sound (-rootKExpr) sLow sLow lLow lHigh (sLow : ℝ) l
      ⟨le_rfl, le_rfl⟩ hl' root_numerics.2.2.2.2.2.2.1
    have hhi := rootCheck_sound rootKExpr sHigh sHigh lLow lHigh (sHigh : ℝ) l
      ⟨le_rfl, le_rfl⟩ hl' root_numerics.2.2.2.2.2.2.2.1
    exact ⟨by simpa [sLow, Expr.real_neg, neg_pos] using hlo,
      by simpa [sHigh] using hhi⟩
  · have hh := rootCheck_sound (-rootKExpr) (1436743206551200/10^16) (1436743206551200/10^16) lLow lLow
      (1436743206551200/10^16) (lLow : ℝ) (by norm_num) ⟨le_rfl, le_rfl⟩ root_numerics.2.2.2.2.2.2.2.2.1
    simpa [lLow, Expr.real_neg, neg_pos] using hh
  · have hh := rootCheck_sound rootKExpr (1436743206551203/10^16) (1436743206551203/10^16) lLow lLow
      (1436743206551203/10^16) (lLow : ℝ) (by norm_num) ⟨le_rfl, le_rfl⟩ root_numerics.2.2.2.2.2.2.2.2.2.1
    simpa [lLow, Expr.real_neg, neg_pos] using hh
  · intro s hs
    have hs' : s ∈ Icc ((1436743206551200/10^16 : ℚ) : ℝ) ((1436743206551203/10^16 : ℚ) : ℝ) := by
      simpa using hs
    have hh := rootCheck_sound rootGExpr (1436743206551200/10^16) (1436743206551203/10^16) lLow lLow
      s (lLow : ℝ) hs' ⟨le_rfl, le_rfl⟩ root_numerics.2.2.2.2.2.2.2.2.2.2.1
    simpa [lLow, gap_square_eq, Expr.real_neg, neg_pos] using hh
  · have hh := rootCheck_sound (-rootKExpr) (1436743206551098/10^16) (1436743206551098/10^16) lHigh lHigh
      (1436743206551098/10^16) (lHigh : ℝ) (by norm_num) ⟨le_rfl, le_rfl⟩ root_numerics.2.2.2.2.2.2.2.2.2.2.2.1
    simpa [lHigh, Expr.real_neg, neg_pos] using hh
  · have hh := rootCheck_sound rootKExpr (1436743206551102/10^16) (1436743206551102/10^16) lHigh lHigh
      (1436743206551102/10^16) (lHigh : ℝ) (by norm_num) ⟨le_rfl, le_rfl⟩ root_numerics.2.2.2.2.2.2.2.2.2.2.2.2.1
    simpa [lHigh, Expr.real_neg, neg_pos] using hh
  · intro s hs
    have hs' : s ∈ Icc ((1436743206551098/10^16 : ℚ) : ℝ) ((1436743206551102/10^16 : ℚ) : ℝ) := by
      simpa using hs
    have hh := rootCheck_sound (-rootGExpr) (1436743206551098/10^16) (1436743206551102/10^16) lHigh lHigh
      s (lHigh : ℝ) hs' ⟨le_rfl, le_rfl⟩ root_numerics.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simpa [lHigh, gap_square_eq, Expr.real_neg, neg_pos] using hh

theorem diagonal_beta_bounds (s l : ℝ) (h : diagonalCritical s l) :
    boundaryBeta (square s) l ∈ Icc (197271094034/10^12) (197271094039/10^12) := by
  have hs : s ∈ Icc (sLow : ℝ) (sHigh : ℝ) := by simpa [sLow,sHigh] using h.1
  have hl : l ∈ Icc (lLow : ℝ) (lHigh : ℝ) := by simpa [lLow,lHigh] using h.2.1
  have hboxes := rootBoxes_sound sLow sHigh lLow lHigh s l hs hl
  have hGL := (rootGLExpr.simplify).sound _ _ hboxes
  rw [Expr.real_simplify, real_rootGL] at hGL
  have hKL := (rootKLExpr.simplify).sound _ _ hboxes
  rw [Expr.real_simplify, real_rootKL] at hKL
  have hL := Lx.sound _ _ hboxes
  change Encl 0 _ l at hL
  have ht : |(0 : ℝ)| ≤ 1 := by norm_num
  have hbeta : Encl 0 betaI (boundaryBeta (square s) l) := by
    rw [boundaryBeta_square]
    exact hGL.neg.div (hL.mul hKL ht) ht
  have h14 := (hbeta.sub (literal_sound (197271094034/10^12))).positive ht root_numerics.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h15 := ((literal_sound (197271094039/10^12)).sub hbeta).positive ht root_numerics.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  constructor <;> norm_num at h14 h15 ⊢ <;> linarith

private def aPair : Cover := .split true (14733716032755 / 10^14) .leaf .leaf
private def rowLow (j : ℕ) : ℚ :=
  14367432065510 / 10^14 + ((23 / 100 : ℚ) - 14367432065510 / 10^14) * j / 16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem depth_row_00 :
    aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 0) (rowLow 1) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem depth_row_01 :
    aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 1) (rowLow 2) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem depth_row_02 :
    aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 2) (rowLow 3) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem depth_row_03 :
    aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 3) (rowLow 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem depth_row_04 :
    aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 4) (rowLow 5) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem depth_row_05 :
    aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 5) (rowLow 6) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem depth_row_06 :
    aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 6) (rowLow 7) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem depth_row_07 :
    aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 7) (rowLow 8) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem depth_row_08 :
    aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 8) (rowLow 9) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem depth_row_09 :
    aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 9) (rowLow 10) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem depth_row_10 :
    aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 10) (rowLow 11) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem depth_row_11 :
    aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 11) (rowLow 12) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem depth_row_12 :
    aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 12) (rowLow 13) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem depth_row_13 :
    aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 13) (rowLow 14) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem depth_row_14 :
    aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 14) (rowLow 15) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem depth_row_15 :
    aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 15) (rowLow 16) = true := by
  decide +kernel

private theorem depth_band_assembly
    (h00 : aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 0) (rowLow 1) = true)
    (h01 : aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 1) (rowLow 2) = true)
    (h02 : aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 2) (rowLow 3) = true)
    (h03 : aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 3) (rowLow 4) = true)
    (h04 : aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 4) (rowLow 5) = true)
    (h05 : aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 5) (rowLow 6) = true)
    (h06 : aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 6) (rowLow 7) = true)
    (h07 : aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 7) (rowLow 8) = true)
    (h08 : aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 8) (rowLow 9) = true)
    (h09 : aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 9) (rowLow 10) = true)
    (h10 : aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 10) (rowLow 11) = true)
    (h11 : aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 11) (rowLow 12) = true)
    (h12 : aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 12) (rowLow 13) = true)
    (h13 : aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 13) (rowLow 14) = true)
    (h14 : aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 14) (rowLow 15) = true)
    (h15 : aPair.check (14367432065510 / 10^14) (151 / 1000) (rowLow 15) (rowLow 16) = true)
    (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 31) (a b s beta : ℝ)
    (ha : a ∈ Icc (((14367432065510 / 10^14 : ℚ)) : ℝ) (((151 / 1000 : ℚ)) : ℝ))
    (hb : b ∈ Icc (((14367432065510 / 10^14 : ℚ)) : ℝ) (((23 / 100 : ℚ)) : ℝ))
    (hs : s ∈ Icc (14367432065510 / 10^14) (14367432065513 / 10^14))
    (hbeta : beta ∈ Icc (197271094034 / 10^12) (197271094039 / 10^12)) :
    0 < dA (fun q : Param => coeff n q (beta - 2 * (q.1 + q.2 - 2 * s))) (a, b) ∧
      0 < dB (fun q : Param => coeff n q (beta - 2 * (q.1 + q.2 - 2 * s))) (a, b) := by
  have low0 : (rowLow 0 : ℝ) ≤ b := by simpa [rowLow] using hb.1
  have high16 : b ≤ (rowLow 16 : ℝ) := by simpa [rowLow] using hb.2
  by_cases stop1 : b ≤ (rowLow 1 : ℝ)
  · exact Cover.sound aPair _ _ _ _ h00 n hn hn' a b s beta ha ⟨low0, stop1⟩ hs hbeta
  ·
    by_cases stop2 : b ≤ (rowLow 2 : ℝ)
    · exact Cover.sound aPair _ _ _ _ h01 n hn hn' a b s beta ha ⟨(le_of_not_ge stop1), stop2⟩ hs hbeta
    ·
      by_cases stop3 : b ≤ (rowLow 3 : ℝ)
      · exact Cover.sound aPair _ _ _ _ h02 n hn hn' a b s beta ha ⟨(le_of_not_ge stop2), stop3⟩ hs hbeta
      ·
        by_cases stop4 : b ≤ (rowLow 4 : ℝ)
        · exact Cover.sound aPair _ _ _ _ h03 n hn hn' a b s beta ha ⟨(le_of_not_ge stop3), stop4⟩ hs hbeta
        ·
          by_cases stop5 : b ≤ (rowLow 5 : ℝ)
          · exact Cover.sound aPair _ _ _ _ h04 n hn hn' a b s beta ha ⟨(le_of_not_ge stop4), stop5⟩ hs hbeta
          ·
            by_cases stop6 : b ≤ (rowLow 6 : ℝ)
            · exact Cover.sound aPair _ _ _ _ h05 n hn hn' a b s beta ha ⟨(le_of_not_ge stop5), stop6⟩ hs hbeta
            ·
              by_cases stop7 : b ≤ (rowLow 7 : ℝ)
              · exact Cover.sound aPair _ _ _ _ h06 n hn hn' a b s beta ha ⟨(le_of_not_ge stop6), stop7⟩ hs hbeta
              ·
                by_cases stop8 : b ≤ (rowLow 8 : ℝ)
                · exact Cover.sound aPair _ _ _ _ h07 n hn hn' a b s beta ha ⟨(le_of_not_ge stop7), stop8⟩ hs hbeta
                ·
                  by_cases stop9 : b ≤ (rowLow 9 : ℝ)
                  · exact Cover.sound aPair _ _ _ _ h08 n hn hn' a b s beta ha ⟨(le_of_not_ge stop8), stop9⟩ hs hbeta
                  ·
                    by_cases stop10 : b ≤ (rowLow 10 : ℝ)
                    · exact Cover.sound aPair _ _ _ _ h09 n hn hn' a b s beta ha ⟨(le_of_not_ge stop9), stop10⟩ hs hbeta
                    ·
                      by_cases stop11 : b ≤ (rowLow 11 : ℝ)
                      · exact Cover.sound aPair _ _ _ _ h10 n hn hn' a b s beta ha ⟨(le_of_not_ge stop10), stop11⟩ hs hbeta
                      ·
                        by_cases stop12 : b ≤ (rowLow 12 : ℝ)
                        · exact Cover.sound aPair _ _ _ _ h11 n hn hn' a b s beta ha ⟨(le_of_not_ge stop11), stop12⟩ hs hbeta
                        ·
                          by_cases stop13 : b ≤ (rowLow 13 : ℝ)
                          · exact Cover.sound aPair _ _ _ _ h12 n hn hn' a b s beta ha ⟨(le_of_not_ge stop12), stop13⟩ hs hbeta
                          ·
                            by_cases stop14 : b ≤ (rowLow 14 : ℝ)
                            · exact Cover.sound aPair _ _ _ _ h13 n hn hn' a b s beta ha ⟨(le_of_not_ge stop13), stop14⟩ hs hbeta
                            ·
                              by_cases stop15 : b ≤ (rowLow 15 : ℝ)
                              · exact Cover.sound aPair _ _ _ _ h14 n hn hn' a b s beta ha ⟨(le_of_not_ge stop14), stop15⟩ hs hbeta
                              · exact Cover.sound aPair _ _ _ _ h15 n hn hn' a b s beta ha ⟨le_of_not_ge stop15, high16⟩ hs hbeta


/-! ## Finite coefficient signs and assembled calibration -/

private def diagonalBoxes : Fin 4 → J :=
  sliceBoxes (14367432065510 / 10^14) (14367432065513 / 10^14)
    (14367432065510 / 10^14) (14367432065513 / 10^14)

private def diagonalSignCheck : Bool := (List.range 19).all fun j =>
  let n := j + 1
  if 6 ≤ n ∧ n ≤ 9 then ((-(coeffExpr n).simplify).interval diagonalBoxes).pos
  else ((coeffExpr n).simplify.interval diagonalBoxes).pos

private theorem diagonal_coeff_real (s beta : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (coeffExpr n).real (values s s s beta) = coeff n (square s) beta := by
  have hh := real_coeffExpr (values s s s beta) n hn
  have he : beta - 2 * (s + s - 2 * s) = beta := by ring
  simpa [values, square, he] using hh

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem diagonal_signs_certificate : diagonalSignCheck = true := by
  decide +kernel

private theorem diagonal_signs (s beta : ℝ)
    (hs : s ∈ Icc (14367432065510 / 10^14) (14367432065513 / 10^14))
    (hbeta : beta ∈ Icc (197271094034 / 10^12) (197271094039 / 10^12))
    (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 19) :
    if 6 ≤ n ∧ n ≤ 9 then coeff n (square s) beta < 0
    else 0 < coeff n (square s) beta := by
  have hsQ : s ∈ Icc (((14367432065510 / 10^14 : ℚ)) : ℝ)
      (((14367432065513 / 10^14 : ℚ)) : ℝ) := by norm_num at *; exact hs
  have hv := sliceBoxes_sound (14367432065510 / 10^14) (14367432065513 / 10^14)
    (14367432065510 / 10^14) (14367432065513 / 10^14) s s s beta hsQ hsQ hs hbeta
  have hnum := diagonal_signs_certificate
  have hi := List.all_eq_true.mp hnum (n - 1) (List.mem_range.mpr (by omega))
  have hnid : n - 1 + 1 = n := by omega
  change (if 6 ≤ n - 1 + 1 ∧ n - 1 + 1 ≤ 9 then _ else _) = true at hi
  rw [hnid] at hi
  by_cases hbad : 6 ≤ n ∧ n ≤ 9
  · rw [ite_eq_left hbad] at hi ⊢
    have hp := ((-(coeffExpr n).simplify).sound _ _ hv).positive (by norm_num) hi
    simp only [Expr.real_neg, Expr.real_simplify, diagonal_coeff_real s beta n hn] at hp
    linarith
  · rw [ite_eq_right hbad] at hi ⊢
    have hp := ((coeffExpr n).simplify.sound _ _ hv).positive (by norm_num) hi
    simpa only [Expr.real_simplify, diagonal_coeff_real s beta n hn] using hp

private theorem support20 (s : ℝ)
    (hs : s ∈ Icc (14367432065510 / 10^14) (14367432065513 / 10^14)) :
    1 < 20 * s ∧ 6 + 3 * (1 / 2 : ℝ) ^ 20 < 4 * (1 + s ^ 2) ^ 20 := by
  have h0 : 0 ≤ s := by linarith [hs.1]
  constructor
  · linarith [hs.1]
  · have hlo : (14367432065510 / 10^14 : ℝ) ^ 2 ≤ s ^ 2 := by gcongr; exact hs.1
    have hpow : (1 + (14367432065510 / 10^14 : ℝ) ^ 2) ^ 20 ≤ (1 + s ^ 2) ^ 20 := by gcongr
    have hnum : 6 + 3 * (1 / 2 : ℝ) ^ 20 <
        4 * (1 + (14367432065510 / 10^14 : ℝ) ^ 2) ^ 20 := by norm_num
    linarith

private theorem diagonal_calibration_of_depth
    (s l : ℝ)
    (hs : s ∈ Icc (14367432065510 / 10^14) (14367432065513 / 10^14))
    (hbeta : boundaryBeta (square s) l ∈ Icc (197271094034 / 10^12) (197271094039 / 10^12)) :
    DiagonalCalibration s l := by
  let beta := boundaryBeta (square s) l
  have hbpos : 0 < beta := by dsimp only [beta]; linarith [hbeta.1]
  have hbupper : beta ≤ 198 / 1000 := by dsimp only [beta]; linarith [hbeta.2]
  obtain ⟨hs20, htail⟩ := support20 s hs
  refine ⟨hbpos, hbupper, diagonal_signs s beta hs hbeta, hs20, htail, ?_⟩
  intro p hsa ha hab hb
  refine ⟨?_, ?_⟩
  · linarith [hbeta.1, hs.1]
  · intro n hn hn'
    have hsQ : s ∈ Icc (((14367432065510 / 10^14 : ℚ)) : ℝ)
        (((14367432065513 / 10^14 : ℚ)) : ℝ) := by norm_num at *; exact hs
    have hpA : p.1 ∈ Icc (((14367432065510 / 10^14 : ℚ)) : ℝ) (((151 / 1000 : ℚ)) : ℝ) := by
      norm_num at *
      exact ⟨hs.1.trans hsa, ha⟩
    have hpB : p.2 ∈ Icc (((14367432065510 / 10^14 : ℚ)) : ℝ) (((23 / 100 : ℚ)) : ℝ) := by
      norm_num at *
      exact ⟨(hs.1.trans hsa).trans hab, hb⟩
    simpa only [Prod.eta] using
      depth_band_assembly depth_row_00 depth_row_01 depth_row_02 depth_row_03 depth_row_04 depth_row_05 depth_row_06 depth_row_07 depth_row_08 depth_row_09 depth_row_10 depth_row_11 depth_row_12 depth_row_13 depth_row_14 depth_row_15
        n hn hn' p.1 p.2 s beta hpA hpB hs hbeta

end N03

/-- The unique diagonal critical root and all finite calibration inequalities. -/
theorem n03 : FivePointMonotone.PhaseDiagram.Domain.n03Spec := by
  refine ⟨N03.diagonal_root_unique, ?_⟩
  intro s l h
  exact N03.diagonal_calibration_of_depth s l h.1
    (N03.diagonal_beta_bounds s l h)

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain
