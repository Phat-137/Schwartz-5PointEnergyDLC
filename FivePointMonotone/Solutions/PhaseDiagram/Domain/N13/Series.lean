import FivePointMonotone.Solutions.PhaseDiagram.Domain.Bounds

/-!
# Second divided differences of affine functions times exponentials

For the pointwise signs the useful atoms have the form (c + j x) exp x.
Grouping the two contributions to each Taylor coefficient before evaluating
the polynomial is important near a zero of the second derivative.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N13
open Set Fixed

private def horner {α : Type} [Add α] [Mul α] (f : ℕ → α) (x : α) : ℕ → α → α
  | 0, r => r
  | n+1, r => horner f x n (f (n+2) + x*r)

noncomputable section

private def poly (x : ℝ) := ∑ i ∈ Finset.range 16, x^i / i.factorial
private def err (x : ℝ) := (Real.exp x - poly x)/x^16

private lemma exp_poly (x : ℝ) : Real.exp x = poly x + x^16 * err x := by
  by_cases hx : x = 0
  · subst x
    norm_num [poly, Finset.sum_range_succ]
  unfold err
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hx)]
  ring

private lemma err_bound {x : ℝ} (hx : |x| ≤ 4) :
    err x ∈ Icc (-(2 / (16:ℕ).factorial : ℝ)) (2 / (16:ℕ).factorial) := by
  have h : ‖(x:ℂ)‖ / (16:ℕ).succ ≤ 1/2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
    linarith only [hx]
  have he : |Real.exp x - poly x| ≤ |x|^16 / (16:ℕ).factorial * 2 := by
    unfold poly
    convert Complex.exp_bound' h using 1 <;> norm_cast
  by_cases hx₀ : x = 0
  · simp [err,hx₀]; norm_num [Nat.factorial]
  rw [mem_Icc, ← abs_le, err, abs_div, abs_pow, div_le_iff₀ (by positivity)]
  convert he using 1
  ring

/-- The coefficient of x² in the exact second-order expansion. -/
def quad (c j x : ℝ) :=
  horner (fun n => (c+j*n)/n.factorial) x 14
    (j/(15:ℕ).factorial + (c+j*x)*err x)

theorem quad_eq (c j x : ℝ) :
    (c+j*x)*Real.exp x = c+(c+j)*x + quad c j x*x^2 := by
  rw [exp_poly]
  norm_num [poly, Finset.sum_range_succ, quad, horner, Nat.factorial]
  ring

end

private def errBox : Box := ⟨-2*S,2*S,true⟩ / Box.lit (16:ℕ).factorial

def quadBox (c j x : Box) : Box :=
  horner (fun n => (c+j*Box.lit n)/Box.lit n.factorial) x 14
    (j/Box.lit (15:ℕ).factorial + (c+j*x)*errBox)

private lemma hold_horner {a b : Box} {x y : ℝ} {f : ℕ → Box} {g : ℕ → ℝ}
    (hf : ∀ n, Holds (f n) (g n)) (hx : Holds a x) (n : ℕ) (hy : Holds b y) :
    Holds (horner f a n b) (horner g x n y) := by
  induction n generalizing b y with
  | zero => exact hy
  | succ n ih => exact ih ((hf _).add (hx.mul hy))

theorem hold_quad {C J X : Box} {c j x : ℝ} (hc : Holds C c) (hj : Holds J j)
    (hx : Holds X x) (h : |x| ≤ 4) :
    Holds (quadBox C J X) (quad c j x) := by
  have he : Holds errBox (err x) := by
    have h' := err_bound h
    have hf : (0:ℝ) < (16:ℕ).factorial := by positivity
    have hi : err x * (16:ℕ).factorial ∈ Icc (-2:ℝ) 2 :=
      ⟨(div_le_iff₀ hf).mp (by rw [neg_div]; exact h'.1), (le_div_iff₀ hf).mp h'.2⟩
    have ht := (Holds.input (-2*S) (2*S) hi (by push_cast; rfl) (by push_cast; rfl)).div
      (Holds.num (16:ℕ).factorial)
    rw [mul_div_cancel_right₀ _ hf.ne'] at ht
    exact ht
  exact hold_horner (fun n => (hc.add (hj.mul (Holds.num n))).div (Holds.num n.factorial))
    hx _ ((hj.div (Holds.num _)).add ((hc.add (hj.mul hx)).mul he))

end FivePointMonotone.Solutions.PhaseDiagram.Domain.N13
