import FivePointMonotone.TaskStatements.PhaseDiagram.Domain

/-! Upper bounds for the last exponential pair, where the sign of the
seventh and all subsequent coefficients can be used directly. -/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N10

private lemma tail_pos {x Q : ℝ} (hx : 0 ≤ x) (hQ : Q ≤ 7) :
    (Q - x) * Real.exp x - Q - (Q - 1) * x ≤
    ((Q - 2) / 2 + (Q - 3) * x / 6 + (Q - 4) * x^2 / 24 +
      (Q - 5) * x^3 / 120 + (Q - 6) * x^4 / 720) * x^2 := by
  have h : HasSum (fun n : ℕ => x^n / n.factorial) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have h₇ := (hasSum_nat_add_iff' 7).mpr h
  have h₆ := (hasSum_nat_add_iff' 6).mpr h
  have ht := (h₇.mul_left Q).sub (h₆.mul_left x)
  have hn : ∀ n : ℕ, Q * (x^(n+7) / (n+7).factorial) -
      x * (x^(n+6) / (n+6).factorial) ≤ 0 := by
    intro n
    have hc : Q ≤ (↑(n+7:ℕ):ℝ) := by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) n)]
    have hu : (↑(n+7:ℕ):ℝ) * (x^(n+7) / (n+7).factorial) =
        x * (x^(n+6) / (n+6).factorial) := by
      rw [Nat.factorial_succ (n+6), pow_succ x (n+6)]
      push_cast
      field_simp
      ring
    exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq hu)
  have hneg := (show ∑' n : ℕ, (Q * (x^(n+7) / (n+7).factorial) -
      x * (x^(n+6) / (n+6).factorial)) ≤ 0 from tsum_nonpos hn)
  rw [ht.tsum_eq] at hneg
  norm_num [Finset.sum_range_succ, Nat.factorial] at hneg
  linarith only [hneg]

private lemma tail_neg {x : ℝ} (hx : -(1/2) ≤ x) (hn : x ≤ 0) :
    Real.exp x ≤ 1+x+x^2/2 := by
  have h := (abs_le.mp (Real.exp_bound (show |x| ≤ 1 by rw [abs_of_nonpos hn]; linarith)
    (n := 4) (by decide))).2
  rw [abs_of_nonpos hn] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have hnx := neg_nonneg.mpr hn
  have h₁ : 0 ≤ (-x)^3 * (1+x) := mul_nonneg (by positivity) (by linarith)
  have h₂ : 0 ≤ (-x)^3 := by positivity
  linarith only [h,h₁,h₂]

lemma tail_exp {q x Q X : ℝ} (hq : 5 ≤ q) (hqq : q ≤ Q) (hQ : 6 ≤ Q) (hQ' : Q ≤ 7)
    (hx : -(1/2) ≤ x) (hxx : x ≤ X) (hX : 2 ≤ X) :
    (q - x) * Real.exp x - q - (q - 1) * x ≤
      ((Q - 2) / 2 + (Q - 3) * X / 6 + (Q - 4) * X^2 / 24 +
        (Q - 5) * X^3 / 120 + (Q - 6) * X^4 / 720) * x^2 := by
  have hm : (q-x)*Real.exp x-q-(q-1)*x ≤ (Q-x)*Real.exp x-Q-(Q-1)*x := by
    linarith only [mul_nonneg (sub_nonneg.mpr hqq) (sub_nonneg.mpr (Real.add_one_le_exp x))]
  have hX₀ : 0 ≤ X := by linarith
  have high (n : ℕ) (r : ℝ) (hr : r ≤ Q) : 0 ≤ (Q-r)*X^n :=
    mul_nonneg (sub_nonneg.mpr hr) (pow_nonneg hX₀ n)
  refine hm.trans ?_
  rcases le_total 0 x with hp | hn
  · apply (tail_pos hp hQ').trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
    have step (n : ℕ) (r : ℝ) (hr : r ≤ Q) : (Q-r)*x^n ≤ (Q-r)*X^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hxx _) (sub_nonneg.mpr hr)
    linarith only [step 1 3 (by linarith),step 2 4 (by linarith),step 3 5 (by linarith),step 4 6 hQ]
  have hb := mul_le_mul_of_nonneg_left (tail_neg hx hn) (show 0 ≤ Q-x by linarith)
  have hc : -x/2 ≤ (Q-3)*X/6 := by nlinarith
  calc
    _ ≤ ((Q-2)/2 + (-x)/2)*x^2 := by linarith only [hb]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
      linarith only [hc, high 2 4 (by linarith), high 3 5 (by linarith), high 4 6 hQ]

end FivePointMonotone.Solutions.PhaseDiagram.Domain.N10
