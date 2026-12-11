import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.SignsBase

/-!
# The normalized moment polynomials at the endpoint

Second divided powers keep the moment formula regular at d = 0. The
identities hold without division by d and provide exact interval input
for every finite coefficient and both infinite tails.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
open FivePointMonotone.PhaseDiagram.Domain Fixed Set
noncomputable section

/-- The second divided power, including coincident arguments. -/
def sec2 (u v : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => v * sec2 u v n + (n:ℝ) * u^(n-1)

lemma sec2_identity (u v : ℝ) (n : ℕ) :
    (v-u)^2 * sec2 u v n = v^n-u^n-(n:ℝ)*u^(n-1)*(v-u) := by
  induction n with
  | zero => simp [sec2]
  | succ n ih =>
    cases n with
    | zero => simp [sec2]
    | succ k =>
      simp only [sec2, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at *
      rw [pow_succ, pow_succ]
      linear_combination v * ih

lemma sec2_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ) :
    0 ≤ sec2 u v n := by
  induction n with
  | zero => simp [sec2]
  | succ n ih => exact add_nonneg (mul_nonneg hv ih) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu _))

def lower_mom (r d : ℝ) (n : ℕ) : ℝ :=
  -4*n*r + 2*r^2*sec2 1 (1-r*d) n +
    4*r^2*(1/2-d)^2*sec2 1 (1+r*d*(1/2-d)) n

def scaled_mom (r d : ℝ) (n : ℕ) : ℝ :=
  lower_mom r d n + 2*n*(1/2:ℝ)^(n-1) +
    2*sec2 (1/2) (1/2+d) n +
    (2-2*d)^2*sec2 (1/2) (2*(1/2-d)^2) n +
    2^n*r^(2*n)*d^(2*n-2)

lemma lower_mom_identity (r d : ℝ) (n : ℕ) :
    d^2*lower_mom r d n = 2*(1-r*d)^n + 4*(1+r*d*(1/2-d))^n-6 := by
  have hu := sec2_identity 1 (1-r*d) n
  have hz := sec2_identity 1 (1+r*d*(1/2-d)) n
  simp only [one_pow] at hu hz
  dsimp only [lower_mom]
  linear_combination 2*hu + 4*hz

lemma scaled_mom_identity (r d : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    shiftedMoment n (r*d,1/2-d) = d^2*scaled_mom r d n := by
  have hv := sec2_identity (1/2) (1/2+d) n
  have hB := sec2_identity (1/2) (2*(1/2-d)^2) n
  have hA : (2*(r*d)^2)^n = d^2*(2^n*r^(2*n)*d^(2*n-2)) := by
    simp only [mul_pow, ← pow_mul]
    rw [show d^(2*n) = d^(2*n-2)*d^2 by rw [← pow_add]; congr 1; omega]
    ring
  rw [shiftedMoment, Arc.moment_eq, Arc.endpoint_eq n hn, hA]
  have hv' : 1-(1/2-d) = (1/2:ℝ)+d := by ring
  rw [hv']
  dsimp only [scaled_mom]
  linear_combination -(lower_mom_identity r d n) - 2*hv - hB

lemma lower_mom_le {r d : ℝ} (hd : 0 ≤ d) (n : ℕ) (hn : 1 ≤ n) :
    d^2*lower_mom r d n ≤ shiftedMoment n (r*d,1/2-d) := by
  rw [scaled_mom_identity r d n hn]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  dsimp only [scaled_mom]
  have hv := sec2_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (by linarith : 0 ≤ 1/2+d) n
  have hB := sec2_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (by positivity : 0 ≤ 2*(1/2-d)^2) n
  have hr : 0 ≤ r^(2*n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg r) n
  have h₁ : 0 ≤ 2*(n:ℝ)*(1/2:ℝ)^(n-1) := by positivity
  have h₂ : 0 ≤ (2-2*d)^2*sec2 (1/2) (2*(1/2-d)^2) n := mul_nonneg (sq_nonneg _) hB
  have h₃ : 0 ≤ (2:ℝ)^n*r^(2*n)*d^(2*n-2) := by positivity
  linarith only [hv, h₁, h₂, h₃]

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
