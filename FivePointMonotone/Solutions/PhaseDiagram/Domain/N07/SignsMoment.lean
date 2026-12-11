import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.SignsCheck

/-!
# Positive moments beyond the zero of the continued weight

A normalized derivative inequality at order seven makes every later
moment increase with the first depth. The finite and infinite moment
checks are made at the depth where the continued weight vanishes.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
open FivePointMonotone.PhaseDiagram.Domain Fixed Set
noncomputable section

private lemma extend_power {a b x y : ℝ} {m n : ℕ}
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hxy : x ≤ y)
    (h : a*x^m ≤ b*y^m) (hn : m ≤ n) : a*x^n ≤ b*y^n := by
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hxy (mul_nonneg ha (pow_nonneg hx n))).trans
      (mul_le_mul_of_nonneg_right ih (hx.trans hxy))

lemma moment_increase {x₀ x y : ℝ} {n : ℕ} (hn : 7 ≤ n)
    (h₀ : 0 ≤ x₀) (hx : x₀ ≤ x) (hx' : x ≤ 1/2) (hy : 0 < y)
    (hp : (1-x₀)^6 ≤ 2*y*(1+x₀*y)^6) :
    shiftedMoment n (x₀,y) ≤ shiftedMoment n (x,y) := by
  let f := fun t => shiftedMoment n (t,y)
  have hdiff (t : ℝ) (ht : t ∈ Icc x₀ x) : 0 ≤ deriv f t := by
    have ht₀ := h₀.trans ht.1
    have hz := mul_nonneg ht₀ hy.le
    have hstart : 1*(1-t)^6 ≤ 2*y*(1+t*y)^6 := by
      rw [one_mul]
      have h₁ := pow_le_pow_left₀ (by linarith only [ht.2,hx'] : 0 ≤ 1-t)
        (sub_le_sub_left ht.1 1) 6
      have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 1+x₀*y)
        (add_le_add_right (mul_le_mul_of_nonneg_right ht.1 hy.le) 1) 6
      exact h₁.trans (hp.trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))
    have hg := extend_power zero_le_one (by linarith only [ht.2,hx'] : 0 ≤ 1-t)
      (by linarith only [hz,ht₀] : 1-t ≤ 1+t*y) hstart (show 6 ≤ n-1 by omega)
    rw [show deriv f t = _ from (Arc.moment_deriv t y n).deriv]
    exact mul_nonneg (Nat.cast_nonneg _) (by
      linarith only [hg, show 0 ≤ 4*t*(2*t^2)^(n-1) by positivity])
  have hm : MonotoneOn f (Icc x₀ x) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t _ => (Arc.moment_deriv t y n).continuousAt.continuousWithinAt)
    (fun t _ => (Arc.moment_deriv t y n).differentiableAt.differentiableWithinAt)
    (fun t ht => hdiff t (interior_subset ht))
  exact hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx

lemma increase_identity (r d : ℝ) :
    d*(2*(1/2-d)*r*(1+(1/2-d))*powerSum 6 (1+r*d*(1/2-d)) (1-r*d)-2*(1-r*d)^6) =
      2*(1/2-d)*(1+r*d*(1/2-d))^6-(1-r*d)^6 := by
  linear_combination (2*(1/2-d))*powerSum_mul_sub 6 (1+r*d*(1/2-d)) (1-r*d)

lemma momentCheck_sound {r d q a : ℝ} {R D Q : Box} {cutoff : ℕ}
    (hr : Holds R r) (hd : Holds D d) (hq : Holds Q q) (hdpos : 0 < d)
    (hc : momentCheck R D Q cutoff = true) (ha : (r+q/2)*d ≤ a) (ha' : a ≤ 1/2)
    (n : ℕ) (hn : 7 ≤ n) : 0 < shiftedMoment n (a,1/2-d) := by
  simp only [momentCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hcut,hZ⟩,hgap⟩,htail⟩,hinc⟩,hhead⟩ := hc
  have hZholds := hr.add (hq.div Holds.two)
  have hZpos := hZholds.positive hZ
  have hhalf := Holds.one.div Holds.two
  have hab := (hZholds.mul hd).lt (hhalf.sub hd) hgap
  have hs := (hold_lowerMom hZholds hd cutoff).positive htail
  have hbase : 0 < shiftedMoment n ((r+q/2)*d,1/2-d) := by
    by_cases hc : cutoff ≤ n
    · exact moment_tail hZpos.le hdpos hab (by omega : 1 ≤ cutoff) hs hc
    have hp := List.all_eq_true.mp hhead (n-7) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hn] at hp
    have h := (hold_moment hZholds hd n).positive hp
    rw [scaled_mom_identity _ _ n (by omega)]
    exact mul_pos (sq_pos_of_pos hdpos) h
  have hi := (hold_increase hZholds hd).positive hinc
  have hi' := mul_pos hdpos hi
  rw [increase_identity] at hi'
  exact hbase.trans_le (moment_increase hn (mul_nonneg hZpos.le hdpos.le) ha ha'
    ((mul_pos hZpos hdpos).trans hab) (by linarith only [hi']))

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
