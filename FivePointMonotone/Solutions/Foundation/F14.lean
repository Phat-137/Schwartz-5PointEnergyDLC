import FivePointMonotone.TaskStatements.Foundation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.Linarith

namespace FivePointMonotone.Solutions.Foundation

open FivePointMonotone.Foundation
open scoped Matrix Real

/-- In the plane normal to n, use u and n × u as the two coordinate axes. -/
private lemma plane_dot (n u x y : Point) (hn : n ⬝ᵥ n = 1) (hu : u ⬝ᵥ u = 1)
    (hnu : n ⬝ᵥ u = 0) (hx : n ⬝ᵥ x = 0) (hy : n ⬝ᵥ y = 0) :
    x ⬝ᵥ y = (x ⬝ᵥ u) * (y ⬝ᵥ u) + (x ⬝ᵥ n ⨯₃ u) * (y ⬝ᵥ n ⨯₃ u) := by
  have hb : n ⨯₃ u ⬝ᵥ n ⨯₃ u = 1 := by
    rw [cross_dot_cross, hn, hu, hnu, zero_mul, sub_zero, one_mul]
  have h := cross_dot_cross x (n ⨯₃ u) y (n ⨯₃ u)
  rw [hb, mul_one, dotProduct_comm (n ⨯₃ u) y] at h
  simpa only [cross_cross_eq_smul_sub_smul', hx, hy, zero_smul, sub_zero, smul_dotProduct,
    dotProduct_smul, hn, smul_eq_mul, mul_one, mul_comm] using (eq_sub_iff_add_eq.mp h).symm

/-- The four successive gaps and the gap across the cut of arg sum to one turn. -/
private lemma close_args (z : Fin 5 → ℂ) :
    ∃ i j, i ≠ j ∧ Real.cos (2 * π / 5) ≤ Real.cos ((z i).arg - (z j).arg) := by
  by_contra! h
  let θ := fun i => (z i).arg
  let σ := Tuple.sort θ
  let a := θ ∘ σ
  have ha : Monotone a := Tuple.monotone_sort θ
  have gap {d : ℝ} (hd : 0 ≤ d) (hc : Real.cos d < Real.cos (2 * π / 5)) :
      2 * π / 5 < d :=
    lt_of_not_ge fun hle => hc.not_ge
      (Real.cos_le_cos_of_nonneg_of_le_pi hd (by linarith [Real.pi_pos]) hle)
  have step (i j : Fin 5) (hij : i < j) : 2 * π / 5 < a j - a i :=
    gap (sub_nonneg.mpr (ha hij.le)) (h _ _ (σ.injective.ne hij.ne'))
  have wrap : 2 * π / 5 < 2 * π - (a 4 - a 0) := by
    apply gap
    · have hl : -π < a 0 := Complex.neg_pi_lt_arg _
      have hr : a 4 ≤ π := Complex.arg_le_pi _
      linarith
    · rw [Real.cos_two_pi_sub]
      exact h _ _ (σ.injective.ne (by decide : (4 : Fin 5) ≠ 0))
  linarith only [wrap, step 0 1 (by decide), step 1 2 (by decide),
    step 2 3 (by decide), step 3 4 (by decide)]

private lemma nearby (X : Config) (n : Point) (hX : OnSphere X) (hn : dot n n = 1)
    (hp : ∀ i, dot n (X i) = 0) :
    ∃ i j, i ≠ j ∧ Real.cos (2 * π / 5) ≤ ip X i j := by
  let z : Fin 5 → ℂ := fun i => ⟨X i ⬝ᵥ X 0, X i ⬝ᵥ n ⨯₃ X 0⟩
  have coord (i j) : ip X i j = (z i).re * (z j).re + (z i).im * (z j).im :=
    plane_dot n (X 0) (X i) (X j) hn (hX 0) (hp 0) (hp i) (hp j)
  have hz (i) : ‖z i‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, ← coord i i, show ip X i i = 1 from hX i,
      Real.sqrt_one]
  have hnz (i) : z i ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  obtain ⟨i, j, hij, h⟩ := close_args z
  refine ⟨i, j, hij, ?_⟩
  rw [coord]
  simpa only [Real.cos_sub, Complex.cos_arg (hnz i), Complex.cos_arg (hnz j),
    Complex.sin_arg, hz, div_one] using h

theorem f14 : GreatCircleContact where
  nearby X n hX := nearby X n hX.1
  excludes X hX hbound := by
    rintro ⟨n, hn, hp⟩
    obtain ⟨i, j, hij, h⟩ := nearby X n hX.1 hn hp
    have hcos : (3 : ℝ) / 10 < Real.cos (2 * π / 5) := by
      rw [mul_div_assoc, Real.cos_two_mul, Real.cos_pi_div_five]
      have hs : (11 : ℝ) / 5 < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
    exact (hbound i j hij).not_ge (hcos.le.trans h)

end FivePointMonotone.Solutions.Foundation
