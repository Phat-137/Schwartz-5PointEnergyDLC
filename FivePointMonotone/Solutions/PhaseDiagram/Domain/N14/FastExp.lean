import FivePointMonotone.Solutions.PhaseDiagram.Domain.Bounds

/-!
# Exponential bounds for arguments of absolute value at most eight

Use seven terms at x/1024 and ten squarings. The remainder allowance is
10⁻¹⁸ before squaring. The interval validity flag checks the input range.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N14
open Fixed

private def series (a : Box) := Box.sum (fun i => a.pow i / Box.lit i.factorial) 7

private def small (a : Box) : Box :=
  let b := series a
  ⟨b.lo-10^8,b.hi+10^8,b.ok && a.ok && decide (-S ≤ 128*a.lo ∧ 128*a.hi ≤ S)⟩

private def amplify : ℕ → Box → Box
  | 0, a => a
  | n+1, a => let y := amplify n a; y*y

def fastExp (a : Box) : Box := amplify 10 (small (a/1024))

variable {a : Box} {x : ℝ}

private lemma hold_small (ha : Holds a x) : Holds (small a) (Real.exp x) := by
  intro h
  change ((series a).ok && a.ok && decide (-S ≤ 128*a.lo ∧ 128*a.hi ≤ S)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have he := ha h.1.2
  have h₁ : -(S:ℝ) ≤ 128*a.lo := by exact_mod_cast h.2.1
  have h₂ : 128*(a.hi:ℝ) ≤ S := by exact_mod_cast h.2.2
  have hx : |x| ≤ 1/128 := by
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_right _ Holds.spos <;>
      linarith only [he.1, he.2, h₁, h₂]
  let p := ∑ i ∈ Finset.range 7, x^i / i.factorial
  have ht : Holds (series a) p := Holds.sum _ fun i _ => (ha.pow i).div (Holds.num _)
  have herr : |Real.exp x - p| * S ≤ 10^8 := by
    have hb := Real.exp_bound (hx.trans (by norm_num)) (n := 7) (by decide)
    refine (mul_le_mul_of_nonneg_right hb Holds.spos.le).trans ?_
    have hp := pow_le_pow_left₀ (abs_nonneg x) hx 7
    norm_num [Nat.factorial, S]
    linarith only [hp]
  rw [← abs_of_pos Holds.spos, ← abs_mul, sub_mul, abs_le] at herr
  obtain ⟨hL,hU⟩ := ht h.1.1
  dsimp only [small]
  push_cast
  constructor <;> linarith only [hL,hU,herr]

private lemma hold_amplify (ha : Holds a (Real.exp x)) (n : ℕ) :
    Holds (amplify n a) (Real.exp (2^n*x)) := by
  induction n with
  | zero => simpa [amplify]
  | succ n ih =>
    rw [show (2:ℝ)^(n+1)*x = 2^n*x+2^n*x by ring, Real.exp_add]
    exact ih.mul ih

lemma hold_fastExp (ha : Holds a x) : Holds (fastExp a) (Real.exp x) := by
  have hc : Holds 1024 1024 := by change Holds (Box.lit 1024) _; simpa using Holds.num 1024
  have h := hold_amplify (hold_small (ha.div hc)) 10
  rwa [show (2:ℝ)^10*(x/1024) = x by ring] at h

end FivePointMonotone.Solutions.PhaseDiagram.Domain.N14
