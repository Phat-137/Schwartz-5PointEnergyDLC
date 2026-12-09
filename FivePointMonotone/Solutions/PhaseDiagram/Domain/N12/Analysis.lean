import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.Segment
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.RadialRoot

/-!
# A cone for the radial equal-energy competitors

Put δ = m - s, where m is the mean depth. The radial equation cancels the
first variation in m. The sign of k makes the other first variation
nonnegative. Completing the second variation at δ = (4/5)w then rules out
every δ ≤ (4/5)w. The product constraint gives the opposite bound.

The remaining checks use two independent mean value points, one for the
exponent derivative and one for the energy at exponent -1.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N12
open FivePointMonotone.PhaseDiagram.Domain N09 Set
noncomputable section

def Band (s m : ℝ) : Prop := m - s ∈ Icc (-(11/10000)) (7/10000)
def Thin (v : ℝ) : Prop := v ∈ Icc 0 (2/10000)

def ConeTest (J : Jet ℝ) : Prop :=
  0 < J.mm ∧ (4/5)*J.mm + J.mw < 0 ∧
    0 < (4/5)^2 * J.mm + 2*(4/5)*J.mw + J.ww

/-- The coefficient of r is grouped before multiplying by its interval.
This preserves the cancellation coming from radial stationarity. -/
def SignTest (s l m r : ℝ) (P Q : Jet ℝ) : Prop :=
  let D := -l * radialD s l
  let a := 1 - 4*s
  let b := radial s (-1)
  0 < D ∧ 0 < P.ml*r + P.wl ∧
    0 < (4 - 8*(s+m) - P.ml*a/D)*r - P.wl*a/D ∧
    (Q.m - P.ml*b/D)*r + Q.w - P.wl*b/D < 0

structure Checks (s l : ℝ) : Prop where
  cone : ∀ x v, Band s x → Thin v → ConeTest (G x v l)
  signs : ∀ m x v y u r, Band s m → Band s x → Thin v → Band s y → Thin u →
    r ∈ Icc (4/5) (167/50) → SignTest s l m r (G x v l) (G y u (-1))

variable {s l δ v : ℝ} {p : Param}

private lemma product_eq (p : Param) : (mean p)^2 - w p = z p := by
  unfold mean w z
  ring

private lemma mean_band (hs : 15/100 ≤ s) (hp : triangle p) (hz : z p < s^2)
    (hn : NearDiagonal s p) : Band s (mean p) := by
  have hm : 0 ≤ mean p := by
    have ha : 0 ≤ p.1 := hp.1
    have hb := ha.trans hp.2.1
    unfold mean
    positivity
  have hw : 0 ≤ w p := by unfold w; positivity
  have he := product_eq p
  constructor
  · by_contra! h
    have hle : mean p ≤ s - 11/10000 := by linarith only [h]
    linarith only [pow_le_pow_left₀ hm hle 2, he, hw, hn.1, hs]
  · by_contra! h
    have hle : s + 7/10000 ≤ mean p := by linarith only [h]
    linarith only [pow_le_pow_left₀ (by linarith only [hs]) hle 2, he, hn.2, hz, hs]

private lemma band_line (hδ : δ ∈ Icc (-(11/10000)) (7/10000)) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) : Band s (s+t*δ) := by
  unfold Band
  rw [add_sub_cancel_left]
  have h₀ := mul_le_mul_of_nonneg_left hδ.1 ht.1.le
  have h₁ := mul_le_mul_of_nonneg_left hδ.2 ht.1.le
  constructor <;> linarith only [h₀,h₁,ht.2]

private lemma thin_line (hv : Thin v) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : Thin (t*v) :=
  ⟨mul_nonneg ht.1.le hv.1, (mul_le_of_le_one_left hv.1 ht.2.le).trans hv.2⟩

private lemma radial_gradient (hs : 0 < s) (hl : 0 < l)
    (hr : radial s l = 0) (hk : 0 ≤ k l s) :
    (G s 0 l).m = 0 ∧ 0 ≤ (G s 0 l).w := by
  have hm : (G s 0 l).m = -4*l*radial s l := by
    simp only [G, energyJet, Jet.plus, Jet.scale, Jet.times, Jet.unary, Jet.const, Jet.fst,
      Jet.snd, Jet.third, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
      C₀_zero, C₁_zero, radial, gaussian, ← sq, neg_one_mul, mul_neg, sub_eq_add_neg]
    ring
  have hw : 2*s*(G s 0 l).w = 4*l*(radial s l + k l s) := by
    simp only [G, energyJet, Jet.plus, Jet.scale, Jet.times, Jet.unary, Jet.const, Jet.fst,
      Jet.snd, Jet.third, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
      C₀_zero, C₁_zero, radial, k, gaussian, ← sq, neg_one_mul, mul_neg, sub_eq_add_neg]
    ring
  rw [hr, zero_add] at hw
  exact ⟨by rw [hm,hr,mul_zero], nonneg_of_mul_nonneg_right
    (hw.symm ▸ mul_nonneg (by positivity) hk) (by positivity : 0 < 2*s)⟩

private lemma cone_positive {J : Jet ℝ} (h : ConeTest J)
    (hv : 0 < v) (hδ : δ ≤ 4/5*v) : 0 < J.quad δ v := by
  have h₁ := mul_nonneg h.1.le (sq_nonneg (δ-4/5*v))
  have h₂ := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h.2.1.le (sub_nonpos.mpr hδ)) hv.le
  have h₃ := mul_pos h.2.2 (sq_pos_of_pos hv)
  unfold Jet.quad
  linarith only [h₁,h₂,h₃]

private lemma ratio_mem (hs : 15/100 ≤ s) (hc : Checks s l)
    (hk : 0 ≤ k l s) (hl : 0 < l) (hr : radial s l = 0)
    (hv : Thin v) (hv₀ : 0 < v) (hb : δ ∈ Icc (-(11/10000)) (7/10000))
    (hz : (s+δ)^2 - v < s^2) (he : (G (s+δ) v l).v - (G s 0 l).v = 0) :
    δ/v ∈ Icc (4/5) (167/50) := by
  have hδ : 4/5*v < δ := by
    by_contra! h
    have hq := energy_comparison (s := s) (δ := δ) (l := l) (r := 0) hv₀.le
      (fun t ht => cone_positive (hc.cone _ _ (band_line hb ht) (thin_line hv ht)) hv₀ h)
    obtain ⟨hm,hw⟩ := radial_gradient (by linarith only [hs]) hl hr hk
    rw [he,Jet.along,hm,zero_mul,zero_add,zero_div,add_zero] at hq
    exact (mul_nonneg hw hv₀.le).not_gt hq
  have hd : 0 < δ := lt_trans (by positivity) hδ
  refine ⟨(le_div_iff₀ hv₀).mpr hδ.le, (div_le_iff₀ hv₀).mpr ?_⟩
  linarith only [hz, mul_le_mul_of_nonneg_right hs hd.le, sq_nonneg δ, hv₀]

private lemma neg_gap_deriv (s l : ℝ) (p : Param) :
    deriv (fun x => -diagonalGap x s p) l =
      -((G (mean p) (w p) l).l - (G s 0 l).l) := by
  have hw : 0 ≤ w p := by unfold w; positivity
  have h₁ := (runs_G (hasDerivAt_const l (mean p)) (hasDerivAt_const l (w p))
    (hasDerivAt_id' l) hw).v
  have h₂ := (runs_G (hasDerivAt_const l s) (hasDerivAt_const l (0:ℝ))
    (hasDerivAt_id' l) le_rfl).v
  unfold diagonalGap
  simp_rw [energy_square, energy_eq]
  exact (((h₁.sub h₂).neg).congr_deriv (by ring)).deriv

private lemma first_moment (m v : ℝ) : (G m v 0).l = 8*m^2 - 4*m - 2 := by
  simp only [G, energyJet, Jet.plus, Jet.scale, Jet.times, Jet.unary, Jet.const, Jet.fst,
    Jet.snd, Jet.third, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
    C₀_zero, Real.exp_zero]
  ring

private lemma zero_value (s : ℝ) (p : Param) :
    normalizedDifference s p 0 = (4 - 8*(s+mean p))*(mean p-s) := by
  rw [normalizedDifference, ite_eq_left rfl, neg_gap_deriv, first_moment, first_moment]
  ring

private lemma minus_one_value (s : ℝ) (p : Param) :
    normalizedDifference s p (-1) =
      (G (mean p) (w p) (-1)).v - (G s 0 (-1)).v := by
  rw [normalizedDifference, ite_eq_right (by norm_num), diagonalGap, energy_square, energy_eq]
  ring

private lemma finish {m r : ℝ} {P Q : Jet ℝ} (hv : 0 < v) (hδ : δ = r*v)
    (ht : SignTest s l m r P Q) :
    let α := -(P.cross δ v) / (l * radialD s l)
    0 < α ∧ 0 < (4 - 8*(s+m))*δ - α * radial s 0 ∧
    Q.along δ v - α * radial s (-1) < 0 := by
  have h₀ : radial s 0 = 1 - 4*s := by simp [radial,gaussian]; ring
  have hα : -(P.cross δ v) / (l * radialD s l) =
      ((P.ml*r + P.wl)/(-l * radialD s l))*v := by
    rw [Jet.cross,hδ,neg_mul,div_neg]
    ring
  dsimp only
  rw [hα,h₀,hδ,Jet.along]
  refine ⟨mul_pos (div_pos ht.2.1 ht.1) hv, ?_, ?_⟩
  · convert mul_pos ht.2.2.1 hv using 1
    ring
  · convert mul_neg_of_neg_of_pos ht.2.2.2 hv using 1
    ring

lemma signs_of_checks (hs : 15/100 ≤ s) (hc : Checks s l)
    (hk : 0 ≤ k l s) (hp : RadialCompetitor s l p) (hn : NearDiagonal s p) :
    RadialPointSigns s l p := by
  obtain ⟨htri,ha,hb,hz,hl,hr,he⟩ := hp
  have hw : 0 < w p := by
    unfold w
    have : 0 < p.2-p.1 := sub_pos.mpr (ha.trans hb)
    positivity
  have hv : Thin (w p) := ⟨hw.le, hn.2⟩
  have hm := mean_band hs htri hz hn
  let δ := mean p - s
  have hδ : s + δ = mean p := add_sub_cancel _ _
  have hp' : (s+δ)^2 - w p < s^2 := by rw [hδ,product_eq]; exact hz
  unfold diagonalGap at he
  rw [energy_square,energy_eq,← hδ] at he
  have hr' := ratio_mem hs hc hk hl hr hv hw hm hp' he
  obtain ⟨t,ht,hP⟩ := l_change s δ (w p) l hw.le
  obtain ⟨u,hu,hQ⟩ := first_change s δ (w p) (-1) hw.le
  have H := hc.signs _ _ _ _ _ _ hm (band_line hm ht) (thin_line hv ht)
    (band_line hm hu) (thin_line hv hu) hr'
  rw [hδ] at hP hQ
  unfold RadialPointSigns radialAlpha
  rw [neg_gap_deriv, radial_deriv, hP, zero_value, minus_one_value, hQ]
  exact finish hw (div_mul_cancel₀ δ hw.ne').symm H

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N12
