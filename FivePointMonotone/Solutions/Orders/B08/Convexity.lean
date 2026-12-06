import FivePointMonotone.Solutions.Foundation.F2
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.Solutions.Foundation
noncomputable section

open FivePointMonotone.Foundation Set

/-- Extract half of a single positive term. F-2 applies to the remainder
and makes its derivative convex. The extracted term supplies strictness. -/
theorem derivative_strict {f : ℝ → ℝ} {c : ℕ → ℝ} (hf : SeriesData f c)
    (hp : PositiveAtLeast 3 c) : StrictConvexOn ℝ interiorInterval (deriv f) := by
  obtain ⟨n,hn,hc⟩ := hp
  let a := c n / 2
  have ha : 0 < a := half_pos hc
  let g := fun t : ℝ => f t - a * (1+t)^n
  let d := fun k : ℕ => c k - if k = n then a else 0
  have hd : SeriesData g d := by
    constructor
    · intro t ht
      have h := (hf.1 t ht).sub (hasSum_ite_eq n (a * (1+t)^n))
      convert h using 1
      funext k
      by_cases hk : k = n <;> simp [d,hk,sub_mul]
    · intro k
      by_cases hk : k = n
      · subst k; simp [d,a]; linarith
      · simpa [d,hk] using hf.2 k
  have hs := f2.strictness _ _ hd ⟨n,by omega,by simp [d,a]; linarith⟩
  have hg : ConvexOn ℝ interiorInterval (deriv g) := by
    have h1 : ContDiffOn ℝ 2 (deriv g) interiorInterval :=
      hs.2.1.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have h2 : ContDiffOn ℝ 1 (deriv (deriv g)) interiorInterval :=
      h1.deriv_of_isOpen isOpen_Ioo (by norm_num)
    exact convexOn_of_deriv2_nonneg' (convex_Ioo _ _) (h1.differentiableOn (by norm_num))
      (h2.differentiableOn (by norm_num)) fun x hx => (hs.2.2.2.2 x hx).2.2
  have hpow : StrictConvexOn ℝ interiorInterval (fun t : ℝ => (a*n) * (1+t)^(n-1)) := by
    refine ⟨convex_Ioo _ _,?_⟩
    intro x hx y hy hxy u v hu hv huv
    have e := (strictConvexOn_pow (n := n-1) (by omega)).2
      (show 1+x ∈ Ici (0 : ℝ) from by rw [mem_Ici]; linarith [hx.1])
      (show 1+y ∈ Ici (0 : ℝ) from by rw [mem_Ici]; linarith [hy.1])
      (by exact fun h => hxy (add_left_cancel h)) hu hv huv
    simp only [smul_eq_mul] at e ⊢
    rw [show 1+(u*x+v*y) = u*(1+x)+v*(1+y) by linarith]
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    convert mul_lt_mul_of_pos_left e (mul_pos ha hn') using 1
    ring
  refine (hg.add_strictConvexOn hpow).congr ?_
  intro t ht
  have h1 := f2.strictness _ _ hf ⟨n,by omega,hc⟩
  have h2 := ((h1.2.1.differentiableOn (by norm_num) t ht).differentiableAt
    (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  have h3 : HasDerivAt (fun z : ℝ => 1 + z) 1 t := (hasDerivAt_id t).const_add 1
  have h4 := (h2.sub ((h3.pow n).const_mul a)).deriv
  change deriv g t + a*n * (1+t)^(n-1) = _
  change deriv g t = deriv f t - a * (n * (1+t)^(n-1) * 1) at h4
  rw [h4]
  ring

end
end FivePointMonotone.Solutions.Orders.Triple
