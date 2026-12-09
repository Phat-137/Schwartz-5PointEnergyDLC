import FivePointMonotone.Solutions.PhaseDiagram.Domain.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Moment formulas away from the diagonal

All four powers in the numerator of the kernel are kept together.
The derivative formula uses the derivative of the moving weight, -2.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open FivePointMonotone.PhaseDiagram.Domain Fixed Set
open scoped Topology
noncomputable section

lemma moment_eq (n : ℕ) (a b : ℝ) :
    momentAt n (a,b) =
      2*(1-a)^n + 2*(1-b)^n + 4*(1+a*b)^n + (2*a^2)^n + (2*b^2)^n := by
  simp only [momentAt, familyEnergy, Foundation.depthEnergy, ← sub_eq_add_neg, add_sub_cancel]

lemma endpoint_eq (n : ℕ) (hn : 1 ≤ n) :
    momentAt n endpoint = 6 + 3*(1/2 : ℝ)^n := by
  rw [endpoint, moment_eq]
  norm_num [zero_pow (show n ≠ 0 by omega)]
  ring

private lemma sum_diff (n : ℕ) (u v : ℝ) :
    powerSum n u v * (u-v) = u^n - v^n := by
  rw [← geom_sum₂_mul, geom_sum₂_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

def kn (a b : ℝ) (n : ℕ) : ℝ :=
  (a*(1-a)^(n-1) - b*(1-b)^(n-1) - (2*a^2)^n + (2*b^2)^n) / (b-a)

lemma kernel_eq {a b : ℝ} (hab : a < b) (n : ℕ) : momentKernel n (a,b) = kn a b n := by
  unfold kn momentKernel
  apply (eq_div_iff (sub_pos.mpr hab).ne').mpr
  dsimp only
  linear_combination
    a * sum_diff (n-1) (1-a) (1-b) - sum_diff n (2*a^2) (2*b^2)

lemma coeff_one (a b β : ℝ) :
    coeff 1 (a,b) β = 2*(1/2-a-b)*(1/2-a-b-β) := by
  norm_num [coeff, shiftedMoment, moment_eq, endpoint, momentKernel, powerSum]
  ring

lemma moment_deriv (a b : ℝ) (n : ℕ) :
    HasDerivAt (fun x => shiftedMoment n (x,b))
      ((n:ℝ)*(-2*(1-a)^(n-1)+4*b*(1+a*b)^(n-1)+4*a*(2*a^2)^(n-1))) a := by
  simp only [shiftedMoment, moment_eq]
  have hd := hasDerivAt_id' a
  refine ((((((((hd.const_sub 1).pow n).const_mul 2).add_const _).add
    ((((hd.mul_const b).const_add 1).pow n).const_mul 4)).add
    (((hd.pow 2).const_mul 2).pow n)).add_const _).sub_const _).congr_deriv ?_
  dsimp
  ring

lemma kn_deriv {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 2 ≤ n) :
    HasDerivAt (fun x => momentKernel n (x,b))
      (((1-(n:ℝ)*a)*(1-a)^(n-2)-4*n*a*(2*a^2)^(n-1)+kn a b n)/(b-a)) a := by
  have hd := hasDerivAt_id' a
  have hh := ((((hd.mul ((hd.const_sub 1).pow (n-1))).sub_const (b*(1-b)^(n-1))).sub
    (((hd.pow 2).const_mul 2).pow n)).add_const ((2*b^2)^n)).div
      (hd.const_sub b) (sub_pos.mpr hab).ne'
  refine (hh.congr_deriv ?_).congr_of_eventuallyEq ?_
  · dsimp [kn]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      show (1-a)^(n-1) = (1-a)^(n-2)*(1-a) by rw [← pow_succ, show n-2+1 = n-1 by omega],
      show n-1-1 = n-2 by omega]
    have hh' := (sub_pos.mpr hab).ne'
    field_simp
    ring
  · filter_upwards [gt_mem_nhds hab] with x hx
    exact kernel_eq hx _

def rate (a b β : ℝ) (n : ℕ) : ℝ :=
  -2*(1-a)^(n-1)+4*b*(1+a*b)^(n-1)+4*a*(2*a^2)^(n-1)-2*kn a b n +
    β*(((1-(n:ℝ)*a)*(1-a)^(n-2)-4*n*a*(2*a^2)^(n-1)+kn a b n)/(b-a))

theorem coeff_deriv {a b : ℝ} (hab : a < b) (a₀ β₀ : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    deriv (fun x => coeff n (x,b) (β₀-2*(x-a₀))) a =
      (n:ℝ)*rate a b (β₀-2*(a-a₀)) n := by
  have hB := (((hasDerivAt_id' a).sub_const a₀).const_mul 2).const_sub β₀
  have h := (moment_deriv a b n).add ((hB.mul_const ↑n).mul (kn_deriv hab n hn))
  apply (h.congr_deriv _).deriv
  dsimp only [rate]
  rw [kernel_eq hab]
  ring

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
