import FivePointMonotone.Solutions.PhaseDiagram.Domain.N13.ConeBounds
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N13.ConeEnergy
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N13.KSign

/-!
# A cone containing all radial equal-energy competitors

For u = a+b−2s and v = (s−a)(b−s) we prove u > 2v. Under the opposite
assumption, the fifth-degree energy minorant admits a quadratic lower
bound. This quadratic decreases up to 2v and is positive there.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N13
open FivePointMonotone.PhaseDiagram.Domain Set
noncomputable section

private def lower (s u v a b c e d : ℝ) :=
  (a+coeff b c e*v)*u^2 - (3*b+5*e*v)*v*u + (2*c+d*(1-2*s)^2)*v^2

private lemma lower_le {s u v a b c e d : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2)
    (hv : 0 < v) (hv' : v ≤ 37/1000) (hu : u ≤ 2*v) (hc : ConeBounds s v a b c e d) :
    lower s u v a b c e d ≤ conePoly s u v a b c e d := by
  have hu' : u ≤ 74/1000 := by linarith only [hu,hv']
  have h₁ : 0 ≤ c-e*u := by
    linarith only [hc.fourth, mul_le_mul_of_nonneg_left hu' hc.epos.le]
  have h₂ : 0 ≤ (1-2*s)*v := mul_nonneg (by linarith only [hs']) hv.le
  have h₃ : (1-2*s)*v ≤ v-s*u := by
    linarith only [mul_le_mul_of_nonneg_left hu hs.le]
  have h₄ := mul_nonneg hc.dpos.le (sub_nonneg.mpr (pow_le_pow_left₀ h₂ h₃ 2))
  have h₅ := mul_nonneg h₁ (by positivity : 0 ≤ u^4)
  have h₆ := mul_nonneg (mul_nonneg hc.bpos.le (sub_nonneg.mpr hu)) (sq_nonneg u)
  have h₇ := mul_nonneg (mul_nonneg hc.epos.le (sub_nonneg.mpr hu'))
    (mul_nonneg (sq_nonneg u) hv.le)
  unfold lower conePoly coeff
  linarith only [h₄,h₅,h₆,h₇]

private lemma lower_pos {s u v a b c e d : ℝ} (hv : 0 < v) (hu : u ≤ 2*v)
    (hc : ConeBounds s v a b c e d) : 0 < lower s u v a b c e d := by
  have hr := add_pos hc.apos (mul_pos hc.rpos hv)
  have h₁ : 0 ≤ (3*b+5*e*v)*v - (a+coeff b c e*v)*(2*v+u) := by
    linarith only [mul_pos hc.slope hv, mul_le_mul_of_nonneg_left hu hr.le,
      mul_pos hc.epos (sq_pos_of_pos hv)]
  have h₂ := mul_nonneg (sub_nonneg.mpr hu) h₁
  have h₃ := mul_pos hc.value (sq_pos_of_pos hv)
  unfold lower
  linarith only [h₂,h₃]

private lemma small_product {s x y : ℝ} (hs : s ≤ 15778/100000) (hx : x ≤ s)
    (hy : 0 < y) (hu : y-x ≤ 2*x*y) : x*y ≤ 37/1000 := by
  have hx' : x ≤ 158/1000 := by linarith only [hx,hs]
  have hy' : y ≤ 232/1000 := by
    linarith only [hu,hx',mul_le_mul_of_nonneg_right hx' hy.le]
  exact le_trans (mul_le_mul hx' hy' hy.le (by norm_num)) (by norm_num)

theorem cone {s l : ℝ} {p : Param} (hs : s ∈ Icc (15095/100000) (15778/100000))
    (hp : RadialCompetitor s l p) (hk : 0 ≤ k l s) :
    2*(s-p.1)*(p.2-s) < p.1+p.2-2*s := by
  by_contra! h
  have hs' : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
  have hx := sub_pos.mpr hp.2.1
  have hy := sub_pos.mpr hp.2.2.1
  have hv := mul_pos hx hy
  have hv' := small_product hs.2 (sub_le_self s hp.1.1) hy (by linarith only [h])
  have hc := cone_bounds hs hp.2.2.2.2.1 hp.2.2.2.2.2.1 ⟨hv.le,hv'⟩
  rw [mul_assoc] at h
  have hle := lower_le hs' (by linarith only [hs.2]) hv hv' h hc
  exact (lower_pos hv h hc).not_ge (hle.trans (cone_energy hs' hp hk))

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N13
