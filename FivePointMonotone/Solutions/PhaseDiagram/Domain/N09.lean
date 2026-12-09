import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.Segment
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N09.Signs

/-!
# PD-N09. The nesting derivative near the diagonal

Write δ = (a+b)/2 - s and e = w - 2sδ = s²-ab+δ² > 0. On the soft
profile the linear part of the energy difference is c e, with c = G_w ≥ 0.
If δ ≤ 0 the quadratic remainder is strictly positive, so an admissible
competitor has δ > 0.

For δ > 0, combine the quadratic form of the energy Hessian with the
first variation of the exponent derivative. Substituting w = e+2sδ gives
three positive coefficients in δ and e. This yields the strict derivative
test without dividing by either the product deficit or the squared
half-difference.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain
open FivePointMonotone.PhaseDiagram.Domain Set
noncomputable section
namespace N09

private lemma geometry {s : ℝ} {p : Param} (hs : 143/1000 ≤ s)
    (hp : triangle p) (hz : z p < s^2) (hn : NearDiagonal s p) :
    mean p - s ∈ Icc (-(11/10000)) (7/10000) ∧
      w p ∈ Icc 0 (2/10000) ∧ 0 < w p - 2*s*(mean p - s) := by
  have hm : 0 ≤ mean p := div_nonneg (add_nonneg hp.1 (hp.1.trans hp.2.1)) (by norm_num)
  have hw : 0 ≤ w p := by unfold w; positivity
  have hsq : (mean p)^2 = z p + w p := by unfold mean z w; ring
  refine ⟨⟨?_, ?_⟩, ⟨hw, hn.2⟩, ?_⟩
  · by_contra! h
    have hlt : (mean p)^2 < (s-11/10000)^2 := sq_lt_sq' (by linarith) (by linarith)
    linarith only [hs, hsq, hlt, hn.1, hw]
  · by_contra! h
    have hlt : (s+7/10000)^2 < (mean p)^2 := sq_lt_sq' (by linarith) (by linarith)
    linarith only [hs, hsq, hlt, hz, hn.2]
  · linarith only [hz, hsq, sq_nonneg (mean p - s)]

private lemma quad_pos {s v δ w : ℝ} {J K : Jet ℝ} (h : Signs s v J K)
    (hδ : δ ≤ 0) (hw : 0 ≤ w) (he : 0 < w-2*s*δ) : 0 < J.quad δ w := by
  unfold Jet.quad
  rcases hδ.eq_or_lt with h₀ | h₀
  · subst δ
    simp only [mul_zero, sub_zero] at he
    simpa using mul_pos h.ww (sq_pos_of_pos he)
  · have hx := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h.mw.le h₀.le) hw
    linarith only [hx, mul_pos h.mm (sq_pos_of_ne_zero h₀.ne), mul_nonneg h.ww.le (sq_nonneg w)]

private lemma combined_pos {s v δ w : ℝ} {J K : Jet ℝ} (h : Signs s v J K)
    (hs : 0 < s) (hδ : 0 < δ) (he : 0 < w-2*s*δ) :
    0 < s*J.quad δ w + v*K.cross δ w*(w-2*s*δ) := by
  have hd := mul_pos (mul_pos hs h.d₂) (sq_pos_of_pos hδ)
  have hm := mul_pos (mul_pos h.de hδ) he
  have hw := mul_pos h.e₂ (sq_pos_of_pos he)
  unfold Jet.quad Jet.cross
  linarith only [add_pos (add_pos hd hm) hw]

private lemma criterion {s δ w l v : ℝ} (hs : 0 < s) (hl : 0 < l)
    (hr : 0 ≤ radial s l) (hk : k l s = 0) (hw : 0 ≤ w) (he : 0 < w-2*s*δ)
    (signs : ∀ t ∈ Ioo (0:ℝ) 1, ∀ r ∈ Ioo (0:ℝ) 1,
      Signs s v (G (s+t*δ) (t*w) l) (G (s+r*δ) (r*w) l))
    (hgap : (G (s+δ) w l).v - (G s 0 l).v ≤ 0) :
    -v*((G (s+δ) w l).l - (G s 0 l).l) - (G s 0 l).m < 0 := by
  obtain ⟨hm, hc⟩ := gradient_square hs hl hr hk
  obtain ⟨r,hr',hchange⟩ := l_change s δ w l hw
  have linear : (G s 0 l).along δ w = (G s 0 l).w*(w-2*s*δ) := by
    unfold Jet.along
    rw [hm]
    ring
  have compare (q : ℝ) (hq : ∀ t ∈ Ioo (0:ℝ) 1, q < (G (s+t*δ) (t*w) l).quad δ w) :
      (G s 0 l).w*(w-2*s*δ) + q/2 < 0 := by
    rw [← linear]
    exact (energy_comparison hw hq).trans_le hgap
  have hδ : 0 < δ := by
    by_contra! hδ
    have h := compare 0 (fun t ht => quad_pos (signs t ht r hr') hδ hw he)
    linarith only [h, mul_nonneg hc he.le]
  rw [hchange, hm]
  by_contra! hbad
  have hbound : v*(G (s+r*δ) (r*w) l).cross δ w ≤ 2*s*(G s 0 l).w := by
    linarith only [hbad]
  have lower (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      -2*(G s 0 l).w*(w-2*s*δ) < (G (s+t*δ) (t*w) l).quad δ w := by
    apply lt_of_mul_lt_mul_left _ hs.le
    linarith only [combined_pos (signs t ht r hr') hs hδ he,
      mul_le_mul_of_nonneg_right hbound he.le]
  linarith only [compare _ lower]

end N09
open N09

theorem n09 : n09Spec := by
  intro t m s₀ l₀ L ht hs₀ hL s hst hr p hp hz hn hgap
  have hs : s ∈ Ico (143/1000) (158/1000) := by
    constructor <;> linarith only [ht.1.1, hs₀.1.2, hst.1, hst.2]
  have hs' : 0 < s := by linarith only [hs.1]
  obtain ⟨hu, hd⟩ := profile_deriv hL ⟨hs.1, hs.2.le⟩ hs.2
  obtain ⟨hl, hk, _⟩ := hL.2 s ⟨hs',hs.2.le⟩
  obtain ⟨hδ, hw, he⟩ := geometry hs.1 hp hz hn
  have hsum : s+(mean p-s) = mean p := by ring
  have hF : (G (s+(mean p-s)) (w p) (L s)).v - (G s 0 (L s)).v ≤ 0 := by
    rw [hsum, ← energy_eq, ← energy_square]
    exact hgap
  have h := criterion hs' hl hr hk hw.1 he
    (fun _ ht _ hr => segment_signs hs hu hδ hw ht hr) hF
  rw [hsum] at h
  rw [gap_derivative hd]
  exact h

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain
