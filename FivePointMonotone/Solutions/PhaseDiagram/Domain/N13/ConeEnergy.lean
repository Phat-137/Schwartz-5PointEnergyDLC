import FivePointMonotone.Solutions.PhaseDiagram.Domain.N13.ConeDefs
import Mathlib.Analysis.Calculus.Taylor

/-!
# A fifth-degree lower bound for the energy gap

Odd Taylor polynomials of the exponential are global minorants. We use
degree five for the two linear arguments and degree three for the product
and the quadratic arguments. The quadratic arguments leave an additional
nonnegative fourth-order term.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N13
open FivePointMonotone.PhaseDiagram.Domain FivePointMonotone.Foundation Set
noncomputable section

private lemma odd_lower (x : ℝ) (n : ℕ) (hn : Even (n+1)) :
    ∑ i ∈ Finset.range (n+1), x^i / i.factorial ≤ Real.exp x := by
  by_cases hx : 0 = x
  · subst x
    rw [Finset.sum_range_succ', Real.exp_zero]
    simp
  have hall (i : ℕ) : iteratedDerivWithin i Real.exp (uIcc 0 x) 0 = 1 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      Real.contDiff_exp.contDiffAt left_mem_uIcc, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.exp_zero]
  obtain ⟨t, -, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n)
    hx Real.contDiff_exp.contDiffOn
  rw [taylor_within_apply, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, sub_zero] at h
  simp only [hall,smul_eq_mul,mul_one,← div_eq_inv_mul] at h
  exact sub_nonneg.mp (h.ge.trans' (div_nonneg (mul_nonneg (Real.exp_pos _).le
    (hn.pow_nonneg _)) (by positivity)))

private lemma lower₃ (x y : ℝ) :
    Real.exp x*(1+y+y^2/2+y^3/6) ≤ Real.exp (x+y) := by
  rw [Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simpa [Finset.sum_range_succ, Nat.factorial] using odd_lower y 3 (by decide)

private lemma lower₅ (x y : ℝ) :
    Real.exp x*(1+y+y^2/2+y^3/6+y^4/24+y^5/120) ≤ Real.exp (x+y) := by
  rw [Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simpa [Finset.sum_range_succ, Nat.factorial] using odd_lower y 5 (by decide)

private lemma top_lower (s t : ℝ) {l : ℝ} (hl : 0 < l) :
    Real.exp (l*(2*s^2-1)) * (1 + 4*l*s*t + (2*l+8*l^2*s^2)*t^2 +
      (8*l^2*s+32*l^3*s^3/3)*t^3) ≤ Real.exp (l*(2*(s+t)^2-1)) := by
  have ht := lower₃ (l*(2*s^2-1)) (2*l*(2*s+t)*t)
  rw [show l*(2*s^2-1)+2*l*(2*s+t)*t = l*(2*(s+t)^2-1) by ring] at ht
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) ht
  have h : 0 ≤ t^4 * (2*l^2 + 4*l^3/3*((t+3*s)^2 + 3*s^2)) := by positivity
  linarith only [h]

private def side (l a : ℝ) := 2*gaussian l (-a)+gaussian l (2*a^2-1)

private def minor (s l t : ℝ) :=
  ca s l*t^2 - cb s l*t^3 + cc s l*t^4 - ce s l*t^5

private lemma side_lower {s l : ℝ} (hl : 0 < l) (hr : radial s l = 0) (a : ℝ) :
    -4*l*s*gaussian l (s^2)*(a-s) + minor s l (a-s) ≤ side l a - side l s := by
  have h := lower₅ (l * -s) (-l*(a-s))
  rw [show l * -s + -l*(a-s) = l * -a by ring] at h
  have ht := top_lower s (a-s) hl
  rw [add_sub_cancel] at ht
  unfold radial gaussian at hr
  unfold side minor ca cb cc ce gaussian
  linear_combination 2 * h + ht + 2*l*(a-s)*hr

private lemma product_lower {s l z : ℝ} (hl : 0 < l) (hz : 0 ≤ z) :
    -4*l*gaussian l (s^2)*(s^2-z) + cd s l*(s^2-z)^2 ≤
      4*(gaussian l z-gaussian l (s^2)) := by
  have h := lower₃ (l*s^2) (-l*(s^2-z))
  rw [show l*s^2+-l*(s^2-z) = l*z by ring] at h
  have he : 0 ≤ 2*l^3/3*Real.exp (l*s^2)*(s^2-z)^2*z := by positivity
  unfold gaussian cd
  linarith only [h,he]

private lemma kernel_lower {s l : ℝ} (hs : 0 < s) (hl : 0 < l)
    (hr : radial s l = 0) (hk : 0 ≤ k l s) : 0 ≤ 2*ca s l - 4*l*gaussian l (s^2) := by
  have he : s*(2*ca s l - 4*l*gaussian l (s^2)) = 2*l*(k l s + radial s l) := by
    unfold ca k radial gaussian
    ring
  rw [hr, add_zero] at he
  exact nonneg_of_mul_nonneg_right (he.symm ▸ mul_nonneg (by positivity) hk) hs

private lemma combine (s l a b : ℝ) :
    conePoly s (a+b-2*s) ((s-a)*(b-s)) (ca s l) (cb s l) (cc s l) (ce s l) (cd s l) +
        (2*ca s l-4*l*gaussian l (s^2))*((s-a)*(b-s)) =
      (-4*l*s*gaussian l (s^2)*(a-s) + minor s l (a-s)) +
      (-4*l*s*gaussian l (s^2)*(b-s) + minor s l (b-s)) +
      (-4*l*gaussian l (s^2)*(s^2-a*b) + cd s l*(s^2-a*b)^2) := by
  unfold conePoly minor
  ring

theorem cone_energy {s l : ℝ} {p : Param} (hs : 0 < s) (hp : RadialCompetitor s l p)
    (hk : 0 ≤ k l s) :
    conePoly s (p.1+p.2-2*s) ((s-p.1)*(p.2-s))
      (ca s l) (cb s l) (cc s l) (ce s l) (cd s l) ≤ 0 := by
  obtain ⟨ht,ha,hb,-,hl,hr,he⟩ := hp
  have hside := add_le_add (side_lower hl hr p.1) (side_lower hl hr p.2)
  have h := add_le_add hside (product_lower (s := s) hl (mul_nonneg ht.1 (hs.trans hb).le))
  rw [← combine] at h
  have hv := mul_nonneg (kernel_lower hs hl hr hk)
    (mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hb.le))
  refine le_trans (le_add_of_nonneg_right hv) (le_trans h ?_)
  simp only [diagonalGap, energyAt, familyEnergy, depthEnergy, square, ← sq] at he
  unfold side
  linarith only [he]

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N13
