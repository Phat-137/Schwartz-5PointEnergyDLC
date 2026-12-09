import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.Energy

/-!
# A strict energy comparison on the small-mean side

Exponential tangents are taken at the square of depth s. One mixed
term in the first pair of exponentials pays for replacing the mean
by s in the even part of the last pair.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N09
open FivePointMonotone.PhaseDiagram.Domain
noncomputable section

private theorem even_lower {x : ℝ} (hx : 0 ≤ x) : 1 + x / 2 ≤ C₀ x := by
  let r := Real.sqrt x
  have h := (Real.hasSum_cosh r).summable.sum_le_tsum (Finset.range 2)
    (fun n _ => div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (by positivity))
  rw [(Real.hasSum_cosh r).tsum_eq, ← C₀_sq, show r^2 = x from Real.sq_sqrt hx] at h
  norm_num [Finset.sum_range_succ, Nat.factorial, r, Real.sq_sqrt hx] at h
  exact h

private lemma tangent (x y : ℝ) : Real.exp x * (1+(y-x)) ≤ Real.exp y := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_sub_cancel, add_comm (y-x)] at h
  exact h

private lemma strict_tangent {x y : ℝ} (hxy : y < x) :
    Real.exp x * (1+(y-x)) < Real.exp y := by
  have h := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_ne_zero.mpr hxy.ne)) (Real.exp_pos x)
  rw [← Real.exp_add, add_sub_cancel, add_comm (y-x)] at h
  exact h

private lemma bottom {s m w l : ℝ} (hl : 0 < l) (hw : 0 ≤ w) :
    gaussian l (-s) * (1 + l*(s-m)) * (1+l^2*w/2) ≤
      Real.exp (-1 * (l*m)) * C₀ (l*l*w) := by
  have h := tangent (l * -s) (-1*(l*m))
  rw [show -1*(l*m) - l * -s = l*(s-m) by ring] at h
  refine mul_le_mul h ?_ (by positivity) (Real.exp_pos _).le
  rw [sq]
  exact even_lower (by positivity)

private lemma top {s m w l : ℝ} (hs : 0 < s) (hm : 0 ≤ m) (hms : m ≤ s)
    (hl : 0 < l) (hw : 0 ≤ w) :
    gaussian l (2*s^2-1) *
        (1+4*l*s*(m-s)+2*l*w+8*l^2*w*(s^2-(2*s+4*l*s^3)*(s-m))) ≤
      Real.exp (l*(2*(m*m+w)+ -1)) * C₀ (16*(l*l*w*(m*m))) := by
  let a := l*(2*s^2-1)
  let b := l*(2*(m*m+w) + -1)
  have ht : Real.exp a * (1+4*l*s*(m-s)+2*l*w) ≤ Real.exp b := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos a).le) (tangent a b)
    dsimp [a,b]
    nlinarith only [mul_nonneg hl.le (sq_nonneg (m-s))]
  have hm' : Real.exp a * (s^2-(2*s+4*l*s^3)*(s-m)) ≤ Real.exp b * (m*m) := by
    have h := mul_le_mul_of_nonneg_right ht (mul_self_nonneg m)
    rw [mul_assoc] at h
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos a).le) h
    have H := mul_le_mul_of_nonneg_right (sq_le_sq₀ hm hs.le |>.mpr hms)
      (show 0 ≤ 4*l*s*(s-m) by have := sub_nonneg.mpr hms; positivity)
    nlinarith only [H, sq_nonneg (m-s), show 0 ≤ 2*l*w*(m*m) by positivity]
  have hlast := mul_le_mul_of_nonneg_left
    (even_lower (show 0 ≤ 16*(l*l*w*(m*m)) by positivity)) (Real.exp_pos b).le
  refine le_trans ?_ hlast
  change Real.exp a * _ ≤ Real.exp b * _
  linarith only [ht, mul_le_mul_of_nonneg_left hm' (show 0 ≤ 8*l^2*w by positivity)]

private lemma loss {s l : ℝ} (hs : 0 < s) (hs' : s ≤ 16/100)
    (hl : 6 ≤ l) (hl' : l ≤ 7) :
    16*l^2 * gaussian l (2*s^2-1) * (2*s+4*l*s^3) ≤ 2*l^3 * gaussian l (-s) := by
  have hl₀ : 0 < l := by linarith
  have hg : gaussian l (2*s^2-1) ≤ gaussian l (-s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith) hl₀.le)
  have hc : 8*(2*s+4*l*s^3) ≤ l := by
    have h := mul_le_mul hl' (pow_le_pow_left₀ hs.le hs' 3) (by positivity) (by norm_num)
    linarith
  calc
    _ = 2*l^2 * (8*(2*s+4*l*s^3)) * gaussian l (2*s^2-1) := by ring
    _ ≤ 2*l^2 * l * gaussian l (-s) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hg (Real.exp_pos _).le (by positivity)
    _ = _ := by ring


/-- Strict comparison whenever the mean is at most the reference depth.
The product term is strict because the product has decreased. -/
theorem mean_gt_of_gap {s l : ℝ} {p : Param} (hs : 0 < s) (hs' : s ≤ 16/100)
    (hl : 6 ≤ l) (hl' : l ≤ 7) (hr : 0 ≤ radial s l) (hk : k l s = 0)
    (hp : triangle p) (hz : z p < s^2) (hf : diagonalGap l s p ≤ 0) : s < mean p := by
  by_contra! hms
  let m := mean p
  let W := w p
  let A := gaussian l (-s)
  let B := gaussian l (s^2)
  let D := gaussian l (2*s^2-1)
  have hl₀ : 0 < l := by linarith
  have hm : 0 ≤ m := by dsimp [m,mean]; linarith only [hp.1,hp.2.1]
  have hw : 0 ≤ W := div_nonneg (sq_nonneg _) (by norm_num)
  have hδ : 0 ≤ s-m := sub_nonneg.mpr hms
  have hz' : m*m + -1*W < s^2 := by
    rw [show m*m + -1*W = z p by dsimp [m,mean,W,w,z]; ring]
    exact hz
  have ht := top hs hm hms hl₀ hw
  have hb := bottom (s := s) (m := m) hl₀ hw
  have hc : B * (1+l*(2*s*(m-s)-W)) < Real.exp (l*(m*m + -1*W)) := by
    apply lt_of_le_of_lt _ (strict_tangent (mul_lt_mul_of_pos_left hz' hl₀))
    exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hl₀.le (sq_nonneg (m-s))])
      (Real.exp_pos _).le
  have hloss := mul_le_mul_of_nonneg_right (loss hs hs' hl hl') (mul_nonneg hδ hw)
  have he : 0 ≤ 2*l^2*A - 4*l*B + 4*l*D*(1+4*l*s^2) := by
    apply nonneg_of_mul_nonneg_left _ hs
    rw [show (2*l^2*A - 4*l*B + 4*l*D*(1+4*l*s^2))*s = 2*l*(radial s l + k l s) by
      dsimp [A,B,D,radial,k]; ring, hk, add_zero]
    exact mul_nonneg (by positivity) hr
  have hg : 0 ≤ 4*l*radial s l*(s-m) := mul_nonneg (mul_nonneg (by positivity) hr) hδ
  have hw' := mul_nonneg he hw
  have hsq : energyAt l (square s) = 4*A + 4*B + 2*D := by
    dsimp [energyAt, familyEnergy, FivePointMonotone.Foundation.depthEnergy, square, A, B, D]
    rw [← sq]; ring
  rw [diagonalGap, energy_eq, hsq] at hf
  change 4*(Real.exp (-1*(l*m))*C₀ (l*l*W)) + 4*Real.exp (l*(m*m + -1*W)) +
    2*(Real.exp (l*(2*(m*m+W)+ -1))*C₀ (16*(l*l*W*(m*m)))) - (4*A+4*B+2*D) ≤ 0 at hf
  unfold radial at hg
  dsimp only [A,B,D] at hc hw' hf
  linarith only [hb,hc,ht,hg,hw',hloss,hf]

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N09
