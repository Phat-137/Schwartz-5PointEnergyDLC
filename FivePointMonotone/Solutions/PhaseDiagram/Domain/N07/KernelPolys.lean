import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.SignsBase

/-!
# The moment kernel in endpoint coordinates

Writing `a = r*d` and `b = 1/2-d` extracts the vanishing factor `d`
without introducing a division by `d`. The resulting polynomial
numerator also gives an expression at the endpoint `d = 0`.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
open FivePointMonotone.PhaseDiagram.Domain
noncomputable section

theorem powerSum_mul_sub (n : ℕ) (u v : ℝ) :
    powerSum n u v * (u-v) = u^n-v^n := by
  rw [← geom_sum₂_mul, geom_sum₂_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

def scaled_k (r d : ℝ) (n : ℕ) : ℝ :=
  let b := 1/2-d
  let a := r*d
  let u := 1-a
  let v := 1-b
  let A := 2*a^2
  let B := 2*b^2
  (r*u^(n-1)-2*r^2*d*A^(n-1) -
    (2*b*v^(n-1)+2*b^2*(3-2*d)*powerSum (n-1) v B))/(b-a)

theorem kernel_scaled {r d : ℝ} {n : ℕ} (hab : r*d < 1/2-d) (hn : 1 ≤ n) :
    momentKernel n (r*d,1/2-d) = d*scaled_k r d n := by
  rw [Arc.kernel_eq hab]
  unfold Arc.kn scaled_k
  dsimp only
  have hsum := powerSum_mul_sub (n-1) (1-(1/2-d)) (2*(1/2-d)^2)
  have hp (x : ℝ) : x^n = x^(n-1)*x := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hp (2*(r*d)^2), hp (2*(1/2-d)^2)]
  rw [← mul_div_assoc]
  congr 1
  linear_combination (2*(1/2-d)^2) * hsum

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
