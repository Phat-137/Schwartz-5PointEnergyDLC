import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.Mean

/-!
# Exclusion near the square for the endpoint soft potential

The product exponential only needs a tangent. For the apex terms we
retain the quadratic in the displacement of the mean and the fourth
power in the half-difference. In the ordered triangle these bounds
exclude every competitor with second depth at most 1/5.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N14
open FivePointMonotone.PhaseDiagram.Domain Set Fixed N09
noncomputable section

private lemma C_lower {x : ℝ} (hx : 0 ≤ x) : 1+x/2+x^2/24 ≤ C₀ x := by
  let r := Real.sqrt x
  have h := (Real.hasSum_cosh r).summable.sum_le_tsum (Finset.range 3)
    (fun n _ => div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (by positivity))
  rw [(Real.hasSum_cosh r).tsum_eq, ← C₀_sq, show r^2 = x from Real.sq_sqrt hx] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rwa [show r^4 = (r^2)^2 by ring, show r^2 = x from Real.sq_sqrt hx] at h

private lemma reduced {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 6/100) :
    1-v+(48/100)*v^2 ≤ Real.exp (-v) := by
  have h := (abs_le.mp (Real.exp_bound (show |-v| ≤ 1 by rw [abs_neg,abs_of_nonneg hv]; linarith)
    (n := 3) (by decide))).1
  rw [abs_neg, abs_of_nonneg hv] at h
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  nlinarith only [h,mul_le_mul_of_nonneg_right hv' (sq_nonneg v), sq_nonneg v]

private lemma apex {v x : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 6/100) (hx : 0 ≤ x) :
    1-v+(48/100)*v^2+(1-v)*x/2+(94/100)*x^2/24 ≤ Real.exp (-v)*C₀ x := by
  have h₁ : 1-v ≤ Real.exp (-v) := by linarith only [Real.add_one_le_exp (-v)]
  have h₂ : 94/100 ≤ Real.exp (-v) := by linarith only [h₁,hv']
  have h₃ := mul_le_mul_of_nonneg_left (C_lower hx) (Real.exp_pos (-v)).le
  linarith only [reduced hv hv',mul_le_mul_of_nonneg_right h₁ hx,
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg x),h₃]

private def diagW (s l : ℝ) : ℝ :=
  2*l^2*gaussian l (-s) - 4*l*gaussian l (s^2) +
    4*l*gaussian l (2*s^2-1)*(1+4*l*s^2)

private def c₁ (s l : ℝ) := 4*(48/100)*l^2*gaussian l (-s) + 4*l*gaussian l (s^2)
private def c₂ (s l : ℝ) := -2*l^3*gaussian l (-s)
private def c₃ (s l : ℝ) := 4*(94/100)*l^4*gaussian l (-s)/24

private lemma constants {s l : ℝ} (hs : s ∈ Icc (15095585984 / 10^11) (15095585986 / 10^11))
    (hl : l ∈ Icc (659852651 / 10^8) (659852653 / 10^8)) :
    15/10 < diagW s l ∧ 0 < c₃ s l ∧
    0 < c₁ s l + 2*s*c₂ s l + 4*s^2*c₃ s l ∧ -155 < c₂ s l + 4*s*c₃ s l := by
  have a := Holds.input (15095585984*10^15) (15095585986*10^15) hs
    (by norm_num [S]) (by norm_num [S])
  have b := Holds.input (659852651*10^18) (659852653*10^18) hl
    (by norm_num [S]) (by norm_num [S])
  have h4 : Holds 4 4 := by change Holds (Box.lit 4) _; simpa using Holds.num 4
  have h24 : Holds 24 24 := by change Holds (Box.lit 24) _; simpa using Holds.num 24
  have h15 : Holds ⟨15*10^25,15*10^25,true⟩ (15/10) := by intro _; norm_num [S]
  have h155 : Holds 155 155 := by change Holds (Box.lit 155) _; simpa using Holds.num 155
  have h48 : Holds ⟨48*10^24,48*10^24,true⟩ (48/100) := by intro _; norm_num [S]
  have h94 : Holds ⟨94*10^24,94*10^24,true⟩ (94/100) := by intro _; norm_num [S]
  have A := (b.mul a.neg).exp
  have B := (b.mul (a.pow 2)).exp
  have D := (b.mul ((Holds.two.mul (a.pow 2)).sub Holds.one)).exp
  have P := (((h4.mul h48).mul (b.pow 2)).mul A).add ((h4.mul b).mul B)
  have Q := (Holds.two.neg.mul (b.pow 3)).mul A
  have R := (((h4.mul h94).mul (b.pow 4)).mul A).div h24
  have W := (((Holds.two.mul (b.pow 2)).mul A).sub ((h4.mul b).mul B)).add
    (((h4.mul b).mul D).mul (Holds.one.add ((h4.mul b).mul (a.pow 2))))
  exact ⟨h15.lt W (by decide +kernel), R.positive (by decide +kernel),
    ((P.add ((Holds.two.mul a).mul Q)).add ((h4.mul (a.pow 2)).mul R)).positive (by decide +kernel),
    h155.neg.lt (Q.add ((h4.mul a).mul R)) (by decide +kernel)⟩


private lemma pair_term {s l d W : ℝ} (hs : 0 < s) (hl : 0 < l) (hd : 0 ≤ d) (hw : 0 ≤ W) :
    gaussian l (2*s^2-1) * (1+4*l*s*d+2*l*W+8*l^2*s^2*W) ≤
    Real.exp (l*(2*((s+d)*(s+d)+W)+ -1)) * C₀ (16*(l*l*W*((s+d)*(s+d)))) := by
  let x := l*(2*s^2-1)
  let y := l*(2*((s+d)*(s+d)+W)+ -1)
  have h : 4*l*s*d+2*l*W ≤ y-x := by
    dsimp [x,y]
    nlinarith only [mul_nonneg hl.le (sq_nonneg d)]
  have h₁ : Real.exp x * (1+4*l*s*d+2*l*W) ≤ Real.exp y := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, add_sub_cancel] at he
    exact (mul_le_mul_of_nonneg_left (by linarith only [h]) (Real.exp_pos x).le).trans he
  have h₂ : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr (by
    have : 0 ≤ 4*l*s*d+2*l*W := by positivity
    linarith)
  have hu : 8*l^2*s^2*W ≤ 16*(l*l*W*((s+d)*(s+d)))/2 := by
    have hs' := pow_le_pow_left₀ hs.le (show s ≤ s+d by linarith) 2
    linarith only [mul_le_mul_of_nonneg_left hs' (show 0 ≤ l^2*W by positivity)]
  have h₃ := mul_le_mul h₂ hu (by positivity) (Real.exp_pos _).le
  have h₄ := mul_le_mul_of_nonneg_left
    (C_lower (show 0 ≤ 16*(l*l*W*((s+d)*(s+d))) by positivity)) (Real.exp_pos y).le
  change Real.exp x * _ ≤ Real.exp y * _
  linarith only [h₁,h₃,h₄, mul_nonneg (Real.exp_pos y).le
    (sq_nonneg (16*(l*l*W*((s+d)*(s+d)))))]

private lemma lower {s l d W : ℝ} (hs : 0 < s) (hl : 0 < l) (hd : 0 ≤ d) (hw : 0 ≤ W)
    (hld : l*d ≤ 6/100) (hk : k l s = 0) :
    diagW s l * (W-2*s*d) + c₁ s l*d^2 + c₂ s l*d*W + c₃ s l*W^2 ≤
      (G (s+d) W l).v - energyAt l (square s) := by
  have hA := mul_le_mul_of_nonneg_left (apex (mul_nonneg hl.le hd) hld
    (show 0 ≤ l*l*W by positivity)) (Real.exp_pos (l * -s)).le
  rw [← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add,
    show l * -s + -(l*d) = -1 * (l*(s+d)) by ring] at hA
  have hB := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (l*(2*s*d+d^2-W))) (Real.exp_pos (l*s^2)).le
  rw [← Real.exp_add, show l*s^2+l*(2*s*d+d^2-W) = l*((s+d)*(s+d)+ -1*W) by ring] at hB
  have hD := pair_term hs hl hd hw
  have he : energyAt l (square s) =
      4*gaussian l (-s)+4*gaussian l (s^2)+2*gaussian l (2*s^2-1) := by
    dsimp [energyAt,familyEnergy,FivePointMonotone.Foundation.depthEnergy,square]
    rw [← sq]; ring
  rw [he]
  change _ ≤ 4*(Real.exp (-1*(l*(s+d)))*C₀ (l*l*W)) +
    4*Real.exp (l*((s+d)*(s+d)+ -1*W)) +
    2*(Real.exp (l*(2*((s+d)*(s+d)+W)+ -1))*C₀ (16*(l*l*W*((s+d)*(s+d))))) - _
  unfold diagW c₁ c₂ c₃
  unfold k at hk
  unfold gaussian at hk hD ⊢
  linear_combination 4*hA + 4*hB + 2*hD - 4*l*d*hk

lemma near {s l : ℝ} {p : Param}
    (hs : s ∈ Icc (15095585984 / 10^11) (15095585986 / 10^11))
    (hl : l ∈ Icc (659852651 / 10^8) (659852653 / 10^8))
    (hr : 0 < radial s l) (hk : k l s = 0) (hp : triangle p)
    (_ha : p.1 < s) (_hb : s < p.2) (hz : z p < s^2)
    (hf : diagonalGap l s p = 0) : 1/5 ≤ p.2 := by
  by_contra! h
  have hs₀ : 15/100 ≤ s := by linarith only [hs.1]
  have hs₁ : s ≤ 16/100 := by linarith only [hs.2]
  have h₀ : 0 < s := by linarith only [hs₀]
  have hl₀ : 6 ≤ l := by linarith only [hl.1]
  have hl₁ : l ≤ 7 := by linarith only [hl.2]
  let d := mean p - s
  let W := w p
  have hd : 0 < d := sub_pos.mpr (mean_gt_of_gap h₀ hs₁ hl₀ hl₁ hr.le hk hp hz hf.le)
  have hw : 0 ≤ W := div_nonneg (sq_nonneg _) (by norm_num)
  have hw' : W ≤ 25/10000 := by
    have ha : p.2-p.1 ≤ 1/10 := by dsimp [d,mean] at hd; linarith only [hd, h, hs₀]
    have hb := pow_le_pow_left₀ (sub_nonneg.mpr hp.2.1) ha 2
    dsimp [W,w]; linarith only [hb]
  have he : 0 < W-2*s*d := by
    have heq : W-2*s*d = s^2-z p+d^2 := by dsimp [W,w,d,mean,z]; ring
    rw [heq]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr hz) (sq_nonneg _)
  have hd' : d ≤ 84/10000 := by nlinarith only [he, hw', mul_le_mul_of_nonneg_right hs₀ hd.le]
  have hlow := lower h₀ (by linarith only [hl₀] : 0 < l) hd.le hw
    (by nlinarith only [mul_le_mul hl₁ hd' hd.le (by norm_num)]) hk
  rw [show s+d = mean p by dsimp [d]; ring, ← energy_eq, ← diagonalGap, hf] at hlow
  obtain ⟨hc,hP,hQ,hB⟩ := constants hs hl
  have hlead : 0 < diagW s l + (c₂ s l+4*s*c₃ s l)*d := by
    linarith only [hc,hd',mul_lt_mul_of_pos_right hB hd]
  linarith only [hlow,mul_pos hlead he, mul_pos hQ (sq_pos_of_pos hd),
    mul_nonneg hP.le (sq_nonneg (W-2*s*d))]

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N14
