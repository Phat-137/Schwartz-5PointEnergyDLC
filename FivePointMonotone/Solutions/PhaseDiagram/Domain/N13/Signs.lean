import FivePointMonotone.Solutions.PhaseDiagram.Domain.N13.Bounds

/-!
# The three radial signs from the separated estimates

Write x = s - a, y = b - s, u = y - x and v = xy. On the cone u > 2v,
the positive lower bound for the exponent derivative is a quadratic in u
minus a multiple of v. Three elementary upper bounds for v suffice.
The other two signs follow by completing squares in x and y.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N13
open FivePointMonotone.PhaseDiagram.Domain N12 Set
noncomputable section
attribute [local irreducible] quad

private lemma quadratic {u v : ℝ} (hv : 0 < v) (hc : 2*v < u) (hu : u ≤ 1/4)
    (h₁ : v ≤ 25/1000 + 158/1000*u) (h₂ : v ≤ 55/1000) :
    0 < 71/100*u - 176/100*u^2 - 113/100*v := by
  have h : 0 < u := lt_trans (by positivity) hc
  rcases le_total u (75/1000) with hi | hi
  · linarith only [hc,h,mul_nonneg h.le (sub_nonneg.mpr hi)]
  rcases le_total u (18/100) with hj | hj
  · linarith only [hi,hj,h₁,mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)]
  linarith only [hj,hu,h₂,mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hu)]

private lemma geometry {a b s : ℝ} (hs : s ∈ Icc (15095/100000) (15778/100000))
    (ha : a ∈ Ico (0:ℝ) s) (hb : b ∈ Ioc s (1/2)) (hz : a*b < s^2)
    (hc : 2*(s-a)*(b-s) < a+b-2*s) :
    0 < 71/100*(a+b-2*s) - 176/100*(a+b-2*s)^2 - 113/100*((s-a)*(b-s)) := by
  have hs₀ : 0 < s := by linarith only [hs.1]
  have hs₁ : s ≤ 158/1000 := by linarith only [hs.2]
  have sqs : s^2 ≤ 25/1000 :=
    (pow_le_pow_left₀ hs₀.le hs₁ 2).trans (by norm_num)
  have hu : 0 < a+b-2*s := lt_trans
    (mul_pos (mul_pos (by norm_num) (sub_pos.mpr ha.2)) (sub_pos.mpr hb.1)) hc
  apply quadratic (mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.1)) (by rw [← mul_assoc]; exact hc)
  · have h := mul_nonneg (sub_nonneg.mpr (ha.2.le.trans (hb.1.le.trans hb.2)))
      (sub_nonneg.mpr hb.2)
    linarith only [h,hz,hs.1,sqs]
  · have h := mul_le_mul (sub_le_self s ha.1) (show b-s ≤ s+(a+b-2*s) by linarith only [ha.1])
      (sub_nonneg.mpr hb.1.le) hs₀.le
    linarith only [h,sqs,mul_le_mul_of_nonneg_right hs₁ hu.le]
  · have h := mul_le_mul (sub_le_self s ha.1) (sub_le_sub hb.2 (le_refl s))
      (by linarith only [hb.1]) hs₀.le
    linarith only [h,hs₁,sq_nonneg (s-158/1000)]

private lemma lower {s l a b d : ℝ} (h : Checks s l) (hl : 0 < l)
    (ha : a ∈ Ico (0:ℝ) s) (hb : b ∈ Ioc s (1/2)) (hd : d ∈ Icc (0:ℝ) (25/1000))
    (hu : 0 < a+b-2*s)
    (hq : 0 < 71/100*(a+b-2*s) - 176/100*(a+b-2*s)^2 - 113/100*((s-a)*(b-s))) :
    0 < 2*D s l*(a+b-2*s) + A s l (14/5) a*(s-a)^2 + A s l (14/5) b*(b-s)^2 -
      4*Q s l (14/5)*(s-a)*(b-s) + 4*l*B s l (14/5) d*d^2 := by
  have ha' := (h.both a ⟨ha.1,ha.2.le.trans (hb.1.le.trans hb.2)⟩).1
  have hb' := (h.both b ⟨ha.1.trans (ha.2.le.trans hb.1.le),hb.2⟩).1
  have hprod := mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 4*l)
    (h.product d hd).1.le) (sq_nonneg d)
  linarith only [hq, hprod, mul_le_mul_of_nonneg_right ha'.le (sq_nonneg (s-a)),
    mul_le_mul_of_nonneg_right hb'.le (sq_nonneg (b-s)),
    mul_le_mul_of_nonneg_right h.den.le hu.le, mul_le_mul_of_nonneg_right h.qlow.le
      (mul_nonneg (sub_nonneg.mpr ha.2.le) (sub_nonneg.mpr hb.1.le))]

private lemma upper {s l a b d : ℝ} (h : Checks s l) (hl : 0 < l) (hs : s < 1/4)
    (ha : a ∈ Ico (0:ℝ) s) (hb : b ∈ Ioc s (1/2)) (hd : d ∈ Icc (0:ℝ) (25/1000)) :
    2*D s l*(a+b-2*s) + A s l (13/4) a*(s-a)^2 + A s l (13/4) b*(b-s)^2 -
      4*Q s l (13/4)*(s-a)*(b-s) + 4*l*B s l (13/4) d*d^2 <
      H s l*((2-8*s)*(a+b-2*s) - 2*(a+b-2*s)^2) := by
  have ha' := (h.left a ⟨ha.1,ha.2.le⟩).1
  have hb' := (h.both b ⟨ha.1.trans (ha.2.le.trans hb.1.le),hb.2⟩).2.1
  have hprod := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (by positivity : (0:ℝ) ≤ 4*l) (h.product d hd).2.1.le) (sq_nonneg d)
  have hH : H s l*(1-4*s) = D s l := div_mul_cancel₀ _ (by linarith only [hs])
  have hsq := mul_nonpos_of_nonpos_of_nonneg h.qhigh.le (sq_nonneg (2*(s-a)-(b-s)))
  linarith only [hsq,hprod,mul_lt_mul_of_pos_right ha' (sq_pos_of_pos (sub_pos.mpr ha.2)),
    mul_le_mul_of_nonneg_right hb'.le (sq_nonneg (b-s)),congrArg (· * (a+b-2*s)) hH]

private lemma minus_bound {s l a b d : ℝ} (h : Checks s l) (hs : 0 < s)
    (ha : a ∈ Ico (0:ℝ) s) (hb : b ∈ Ioc s (1/2)) (hd : d ∈ Icc (0:ℝ) (25/1000))
    (he : d = (s-a)*(b-s) - s*(a+b-2*s)) (hu : 0 < a+b-2*s) :
    0 < -2*radial s (-1)*(a+b-2*s) + M s a*(s-a)^2 + M s b*(b-s)^2 -
      4*Real.exp (-(s^2))*((s-a)*(b-s) + quad 1 0 d*d^2) := by
  have ha' := (h.left a ⟨ha.1,ha.2.le⟩).2
  have hb' := (h.both b ⟨ha.1.trans (ha.2.le.trans hb.1.le),hb.2⟩).2.2
  have hv := mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.1)
  have hsr : 2*radial s (-1)/s + 4*Real.exp (-(s^2)) < 504/100 := by
    convert h.neg.2 using 1
    simp only [radial, gaussian, neg_one_mul, neg_neg, neg_sub]
    field_simp
    ring
  have hlin : 2*radial s (-1)*(a+b-2*s) ≤ 2*radial s (-1)/s*((s-a)*(b-s)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs, mul_assoc]
    have hz : (a+b-2*s)*s ≤ (s-a)*(b-s) := by linarith only [hd.1,he]
    exact mul_le_mul_of_nonneg_left hz (mul_nonneg (by norm_num) h.neg.1.le)
  have hprod : 4*Real.exp (-(s^2))*quad 1 0 d ≤ 4*(52/100) := by
    have h₁ := mul_le_mul_of_nonneg_left (h.product d hd).2.2.le (Real.exp_pos (-(s^2))).le
    have h₂ : Real.exp (-(s^2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    linarith only [h₁,h₂]
  have hd₂ : d^2 ≤ 25/1000*((s-a)*(b-s)) := by
    rw [sq]
    exact mul_le_mul hd.2 (by linarith only [he,mul_pos hs hu]) hd.1 (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hprod (sq_nonneg d),hd₂,hlin,
    mul_lt_mul_of_pos_right hsr hv, mul_le_mul_of_nonneg_right ha'.le (sq_nonneg (s-a)),
    mul_le_mul_of_nonneg_right hb'.le (sq_nonneg (b-s)), hv, sq_nonneg (b-s),
    sq_nonneg ((s-a)-74/100*(b-s))]

theorem signs (hs : s ∈ Icc (15095/100000) (15778/100000)) {p : Param}
    (hp : RadialCompetitor s l p) (h : Checks s l)
    (hc : 2*(s-p.1)*(p.2-s) < p.1+p.2-2*s) : RadialPointSigns s l p := by
  obtain ⟨htri,h₁,h₂,hz,hl,hr,he⟩ := hp
  have ha : p.1 ∈ Ico (0:ℝ) s := ⟨htri.1,h₁⟩
  have hb : p.2 ∈ Ioc s (1/2) := ⟨h₂,htri.2.2⟩
  have hs₀ : 0 < s := by linarith only [hs.1]
  have hs₁ : s < 1/4 := by linarith only [hs.2]
  have hu := lt_trans (mul_pos (mul_pos (by norm_num) (sub_pos.mpr h₁)) (sub_pos.mpr h₂)) hc
  have hd : s^2-z p ∈ Icc (0:ℝ) (25/1000) := by
    have hz₀ : 0 ≤ z p := mul_nonneg ha.1 (hs₀.trans h₂).le
    exact ⟨sub_nonneg.mpr hz.le, (sub_le_self _ hz₀).trans
      ((pow_le_pow_left₀ hs₀.le hs.2 2).trans (by norm_num))⟩
  have hlo := lower h hl ha hb hd hu (geometry hs ha hb hz hc)
  have hhi := upper h hl hs₁ ha hb hd
  have hm := minus_bound h hs₀ ha hb hd (by unfold z; ring) hu
  have hG : 0 < gaussian l (s^2) := Real.exp_pos _
  have hD : 0 < D s l := by linarith only [h.den]
  have hα : radialAlpha s l p =
      (slope l p - slope l (square s)) / (gaussian l (s^2)*D s l) := by
    rw [radialAlpha, derivative_eq, radial_deriv, ← radialD_eq hr, neg_mul, neg_div, div_neg]
  have hα₀ : 0 < radialAlpha s l p := by
    rw [hα,slope_eq hl hr he (14/5)]
    exact div_pos (mul_pos hG hlo) (mul_pos hG hD)
  refine ⟨hα₀,?_,?_⟩
  · have h₀ : radial s 0 = 1-4*s := by simp [radial,gaussian]; ring
    rw [hα,slope_eq hl hr he (13/4), at_zero,h₀,mul_div_mul_left _ _ hG.ne']
    apply sub_pos.mpr
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
    unfold H at hhi
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith only [hs₁]), mul_comm (D s l)] at hhi
    exact hhi
  · have h₀ : normalizedDifference s p (-1) < 0 := by
      rw [normalizedDifference, ite_eq_right (by norm_num)]
      rw [← minus_eq s p] at hm
      linarith only [hm]
    exact sub_neg.mpr (h₀.trans (mul_pos hα₀ h.neg.1))

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N13
