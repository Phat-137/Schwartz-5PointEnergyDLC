import FivePointMonotone.Solutions.PhaseDiagram.Domain.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Even exponential series at the diagonal

Writing the even part of the exponential as a series in the square of
its argument avoids singular difference quotients at zero. The first two
derivatives and the function itself use a common coefficient formula.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N09
open Set Fixed
noncomputable section

private def coef (k n : ℕ) : ℝ :=
  ((n+k).factorial : ℝ) / (n.factorial * (2*(n+k)).factorial)

private def C (k : ℕ) (x : ℝ) : ℝ := ∑' n, coef k n * x^n

def C₀ := C 0
def C₁ := C 1
def C₂ := C 2

private lemma coef_pos (k n : ℕ) : 0 < coef k n := by
  unfold coef
  positivity

private lemma majorant (k n : ℕ) {r x : ℝ} (h : |x| ≤ r) :
    ‖coef k n * x^n‖ ≤ r^n / n.factorial := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (coef_pos k n), abs_pow, mul_comm, div_eq_mul_inv]
  refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h _) ?_
    (coef_pos k n).le (pow_nonneg ((abs_nonneg _).trans h) n)
  unfold coef
  have hfac : ((n+k).factorial:ℝ) ≤ (2*(n+k)).factorial :=
    by exact_mod_cast Nat.factorial_le (show n+k ≤ 2*(n+k) by omega)
  rw [div_le_iff₀ (by positivity), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact hfac

private lemma series (k : ℕ) (x : ℝ) : Summable (fun n => coef k n * x^n) :=
  (Real.summable_pow_div_factorial |x|).of_norm_bounded fun n => majorant k n le_rfl

private lemma coef_deriv (k n : ℕ) :
    coef k (n+1) * ((n+1:ℕ):ℝ) = coef (k+1) n := by
  unfold coef
  rw [show n+1+k = n+(k+1) by omega, Nat.factorial_succ n]
  push_cast
  field_simp

private lemma dC (k : ℕ) (x : ℝ) : HasDerivAt (C k) (C (k+1) x) x := by
  let r := |x|+1
  have hx : x ∈ Ioo (-r) r := abs_lt.mp (by dsimp [r]; linarith)
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun n y => coef k (n+1) * y^(n+1))
    (g' := fun n y => coef (k+1) n * y^n)
    (Real.summable_pow_div_factorial r) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => ((hasDerivAt_pow (n+1) y).const_mul _).congr_deriv
      (by rw [← mul_assoc, coef_deriv, Nat.add_sub_cancel]))
    (fun n _ hy => majorant _ n (abs_lt.mpr hy).le) hx
    ((summable_nat_add_iff 1).mpr (series k x)) hx
  refine (h.const_add (coef k 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  intro y
  unfold C
  rw [(series k y).tsum_eq_zero_add]
  simp only [pow_zero, mul_one]

theorem hasDerivAt_C₀ (x : ℝ) (_hx : 0 ≤ x) : HasDerivAt C₀ (C₁ x) x := dC 0 x
theorem hasDerivAt_C₁ (x : ℝ) (_hx : 0 ≤ x) : HasDerivAt C₁ (C₂ x) x := dC 1 x

theorem C₀_sq (x : ℝ) : C₀ (x^2) = Real.cosh x := by
  unfold C₀ C
  refine HasSum.tsum_eq ((Real.hasSum_cosh x).congr_fun ?_)
  intro n
  simp only [coef, Nat.add_zero, ← pow_mul]
  field_simp

private lemma C_zero (k : ℕ) : C k 0 = coef k 0 := by
  unfold C
  rw [(series k 0).tsum_eq_zero_add]
  simp

theorem C₀_zero : C₀ 0 = 1 := by rw [C₀, C_zero]; norm_num [coef]
theorem C₁_zero : C₁ 0 = 1/2 := by rw [C₁, C_zero]; norm_num [coef, Nat.factorial]


private lemma ratio (k n : ℕ) :
    coef k (n+1) * ((n:ℝ)+1) * (2*(2*((n:ℝ)+k)+1)) = coef k n := by
  unfold coef
  rw [show n+1+k = n+k+1 by omega, show 2*(n+k+1) = 2*(n+k)+1+1 by omega,
    Nat.factorial_succ (2*(n+k)+1), Nat.factorial_succ (2*(n+k)),
    Nat.factorial_succ (n+k), Nat.factorial_succ n]
  push_cast
  field_simp
  ring

private lemma half_ratio (k n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    coef k (n+1) * x^(n+1) ≤ (1/2) * (coef k n * x^n) := by
  have hc : coef k (n+1) * 2 ≤ coef k n := by
    have hg : (2:ℝ) ≤ ((n:ℝ)+1) * (2*(2*((n:ℝ)+k)+1)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) k)]
    have h := mul_le_mul_of_nonneg_left hg (coef_pos k (n+1)).le
    rw [← mul_assoc, ratio] at h
    exact h
  rw [pow_succ, ← mul_assoc, mul_right_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [mul_le_of_le_one_right (coef_pos k (n+1)).le hx.2]) (pow_nonneg hx.1 _)

private lemma tail_bound (k m : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (∑' i, coef k (i+m) * x^(i+m)) ∈ Icc 0 (2 * (coef k m * x^m)) := by
  let f := fun i : ℕ => coef k (i+m) * x^(i+m)
  have hf : Summable f := (summable_nat_add_iff m).mpr (series k x)
  have hg : ∀ i, f (i+1) ≤ 1/2 * f i := by
    intro i
    dsimp [f]
    rw [show i+1+m = i+m+1 by omega]
    exact half_ratio _ _ hx
  have h := ((summable_nat_add_iff 1).mpr hf).tsum_le_tsum hg (hf.mul_left (1/2))
  rw [tsum_mul_left] at h
  refine ⟨tsum_nonneg (fun i => mul_nonneg (coef_pos _ _).le (pow_nonneg hx.1 _)), ?_⟩
  have hz := hf.tsum_eq_zero_add
  have h₀ : f 0 = coef k m * x^m := by simp [f]
  change ∑' i, f i ≤ _
  linarith only [hz, h₀, h]


private def coefBox (k n : ℕ) : Box :=
  Box.lit (n+k).factorial / (Box.lit n.factorial * Box.lit (2*(n+k)).factorial)

private lemma hold_coef (k n : ℕ) : Holds (coefBox k n) (coef k n) :=
  (Holds.num _).div ((Holds.num _).mul (Holds.num _))

private def tailBox (a : Box) : Box := ⟨0, a.hi, a.ok⟩

private lemma hold_tail {a : Box} {x y : ℝ} (ha : Holds a x) (hy : y ∈ Icc 0 x) :
    Holds (tailBox a) y := by
  intro h
  exact ⟨by simpa [tailBox] using mul_nonneg hy.1 Holds.spos.le,
    (mul_le_mul_of_nonneg_right hy.2 Holds.spos.le).trans (ha h).2⟩

/-- On [0,1] the tail is at most twice its first term. -/
def CBox (k : ℕ) (a : Box) : Box :=
  Box.sum (fun n => coefBox k n * a.pow n) 4 +
    tailBox (2 * (coefBox k 4 * a.pow 4))

private lemma hold_C (k : ℕ) {a : Box} {x : ℝ} (ha : Holds a x) (hx : x ∈ Icc (0:ℝ) 1) :
    Holds (CBox k a) (C k x) := by
  unfold C
  rw [← (series k x).sum_add_tsum_nat_add 4]
  exact (Holds.sum 4 fun n _ => (hold_coef k n).mul (ha.pow n)).add
    (hold_tail (Holds.two.mul ((hold_coef k 4).mul (ha.pow 4))) (tail_bound k 4 hx))

theorem hold_C₀ {a : Box} {x : ℝ} (ha : Holds a x) (hx : x ∈ Icc (0:ℝ) 1) :
    Holds (CBox 0 a) (C₀ x) := hold_C 0 ha hx

theorem hold_C₁ {a : Box} {x : ℝ} (ha : Holds a x) (hx : x ∈ Icc (0:ℝ) 1) :
    Holds (CBox 1 a) (C₁ x) := hold_C 1 ha hx

theorem hold_C₂ {a : Box} {x : ℝ} (ha : Holds a x) (hx : x ∈ Icc (0:ℝ) 1) :
    Holds (CBox 2 a) (C₂ x) := hold_C 2 ha hx

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N09
