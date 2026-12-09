import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Steps

/-!
# Propagating the signs of the exterior derivative

Shift the index by two. The derivative is then a sum of five geometric
sequences with affine coefficients. A difference at a sequence's own
base lowers the degree of the coefficient. Six differences eliminate
every base except 1+ab, whose coefficient stays strictly positive.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
noncomputable section

private def shift (f : ℕ → ℝ) (n : ℕ) := f (n+2)
private def term (x p q : ℝ) (n : ℕ) := (p+q*n)*x^n

private lemma shift_step (x : ℝ) (f : ℕ → ℝ) : shift (step x f) = step x (shift f) := rfl

private lemma step_add (x : ℝ) (f g : ℕ → ℝ) :
    step x (f+g) = step x f + step x g := by
  funext n
  simp only [step, Pi.add_apply]
  ring

private lemma step_term (r x p q : ℝ) :
    step r (term x p q) = term x ((x-r)*p+x*q) ((x-r)*q) := by
  funext n
  simp only [step, term, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

private lemma term_zero (x : ℝ) : term x 0 0 = 0 := by
  funext n
  simp [term]

private lemma decomposition (a b c : ℝ) :
    let u := 1-a
    let v := 1-b
    let x := 2*a^2
    let y := 2*b^2
    let z := 1+a*b
    let t := (c-2*a)/(b-a)
    let w := (t-2)/(b-a)
    shift (d0 a b c) =
      term u (-2*u + w*a*u + t*(1-2*a)) (-t*a) +
      term v (-w*b*v) 0 +
      term x (4*a*x - w*x*x - t*8*a*x) (-t*4*a*x) +
      term y (w*y*y) 0 + term z (4*b*z) 0 := by
  funext n
  simp only [shift, d0, rate, kn, Pi.add_apply, term, Nat.add_sub_cancel, show n+2-1 = n+1 by omega,
    Nat.cast_add, Nat.cast_ofNat, pow_succ, div_eq_mul_inv]
  ring

private lemma last_positive {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1/2)
    (c : ℝ) (n : ℕ) : 0 < d6 a b c (n+2) := by
  have hb' := ha.trans hab
  have h₁ : 0 < 1+a*b-2*a^2 := by nlinarith [mul_pos ha hb']
  have h₂ : 0 < 1+a*b-2*b^2 := by nlinarith [mul_pos ha hb']
  have h₃ : 0 < 1+a*b-(1-b) := by nlinarith [mul_pos ha hb']
  have h₄ : 0 < 1+a*b-(1-a) := by nlinarith [mul_pos ha hb']
  change 0 < shift (d6 a b c) n
  simp only [d6,d5,d4,d3,d2,d1,shift_step,decomposition,step_add,step_term,sub_self,
    zero_mul,mul_zero,zero_add,add_zero,term_zero,Pi.add_apply,Pi.zero_apply,term]
  positivity

private lemma propagate {f : ℕ → ℝ} {r : ℝ} {m : ℕ} (hr : 0 ≤ r)
    (h : 0 < f m) (hs : ∀ n, m ≤ n → 0 < step r f n) :
    ∀ n, m ≤ n → 0 < f n := by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih => exact (mul_nonneg hr ih.le).trans_lt (sub_pos.mp (hs n hn))

theorem rates_positive {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1/2)
    (h : Initial a b c) (n : ℕ) (hn : 2 ≤ n) : 0 < d0 a b c n := by
  obtain ⟨h₀,h₀',h₁,h₂,h₃,h₃',h₄,h₅⟩ := h
  have hu : 0 ≤ 1-a := by linarith
  have hv : 0 ≤ 1-b := by linarith
  have h₆ : ∀ k, 3 ≤ k → 0 < d6 a b c k := by
    intro k hk
    simpa only [Nat.sub_add_cancel (show 2 ≤ k by omega)] using last_positive ha hab hb c (k-2)
  have p₅ := propagate hu h₅ h₆
  have p₄ := propagate hu h₄ fun k hk => p₅ k (by omega)
  have p₃ := propagate hv h₃' p₄
  have p₂ := propagate (show 0 ≤ 2*b^2 by positivity) h₂ fun k hk =>
    if h : k = 3 then h ▸ h₃ else p₃ k (by omega)
  have p₁ := propagate (show 0 ≤ 2*a^2 by positivity) h₁ p₂
  have p₀ := propagate (show 0 ≤ 2*a^2 by positivity) h₀' p₁
  exact if h : n = 2 then h ▸ h₀ else p₀ n (by omega)

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
