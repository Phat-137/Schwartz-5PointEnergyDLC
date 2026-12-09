import FivePointMonotone.TaskStatements.PhaseDiagram.Domain

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone.PhaseDiagram.Domain
open Set

/-- Bracket a negative value of the gap by two comparison points. On the left,
the axis itself can serve as a comparison point if the gap is already negative. -/
private lemma interval_transfer {d g : ℝ → ℝ} {a r c : ℝ}
    (hd : Continuous d) (hg : StrictConvexOn ℝ (Icc 0 r) g)
    (hr : 0 < d r) (hroot : ∀ x ∈ Ico 0 r, d x = 0 → g x ≤ c)
    (haxis : d 0 < 0 → g 0 < c) (ha : a ∈ Ico 0 r) (hda : d a < 0) :
    g a < c := by
  rcases ha.1.eq_or_lt with h | ha₀
  · subst a
    exact haxis hda
  obtain ⟨v, ⟨hav, hvr⟩, hv⟩ :=
    intermediate_value_Ioo ha.2.le hd.continuousOn
      (show (0 : ℝ) ∈ Ioo (d a) (d r) from ⟨hda, hr⟩)
  obtain ⟨u, ⟨hu₀, hua⟩, hu⟩ : ∃ u ∈ Ico 0 a, g u ≤ c := by
    rcases lt_or_ge (d 0) 0 with h | h
    · exact ⟨0, ⟨le_rfl, ha₀⟩, (haxis h).le⟩
    obtain ⟨u, ⟨hu₀, hua⟩, hu⟩ :=
      intermediate_value_Ico' ha₀.le hd.continuousOn
        (show (0 : ℝ) ∈ Ioc (d a) (d 0) from ⟨hda, h⟩)
    exact ⟨u, ⟨hu₀, hua⟩, hroot u ⟨hu₀, hua.trans ha.2⟩ hu⟩
  have huv := hua.trans hav
  have hv₀ := ha.1.trans hav.le
  have hseg : a ∈ openSegment ℝ u v := by
    rw [openSegment_eq_Ioo huv]
    exact ⟨hua, hav⟩
  exact (hg.lt_on_openSegment ⟨hu₀, (hua.trans ha.2).le⟩ ⟨hv₀, hvr.le⟩ huv.ne hseg).trans_le
    (max_le hu (hroot v ⟨hv₀, hvr⟩ hv))

/-- F0. Equal-energy comparisons imply strict comparisons throughout the strict sublevel set. -/
theorem a20 : a20Spec := by
  rintro s hs l _ hloc hright hleft G _ hconv hanti heq ⟨a, b⟩ hp hz hneg
  have hsb : s < b := (hloc (a, b) hp hz hneg.le).2
  have hb : b ∈ Ioc s (1/2) := ⟨hsb, hp.2.2⟩
  have hb₀ := hs.1.trans hsb
  have hd : Continuous (diagonalGap l s) := by
    unfold diagonalGap energyAt familyEnergy Foundation.depthEnergy gaussian
    fun_prop
  refine interval_transfer (d := fun x => diagonalGap l s (x, b))
    (hd.comp (continuous_id.prodMk continuous_const)) (hconv b hb) (hright b hb) ?_ ?_
    ⟨hp.1, (lt_div_iff₀ hb₀).mpr hz⟩ hneg
  · -- The whole half-open horizontal interval is in the triangle and below the product bound.
    intro x hx hzero
    have hrb : s^2 / b < b := by
      rw [div_lt_iff₀ hb₀, ← sq]
      exact (sq_lt_sq₀ hs.1.le hb₀.le).mpr hsb
    exact heq (x, b) ⟨hx.1, (hx.2.trans hrb).le, hb.2⟩ ((lt_div_iff₀ hb₀).mp hx.2) hzero
  · -- On the axis, find an equal-energy point strictly below b and use strict decrease.
    intro hneg₀
    have hc : Continuous (fun y => diagonalGap l s (0, y)) :=
      hd.comp (continuous_const.prodMk continuous_id)
    obtain ⟨t, ⟨hst, htb⟩, ht⟩ :=
      intermediate_value_Ioo' hsb.le hc.continuousOn
        (show (0 : ℝ) ∈ Ioo (diagonalGap l s (0, b)) (diagonalGap l s (0, s)) from
          ⟨hneg₀, hleft⟩)
    have htI : t ∈ Icc (0 : ℝ) (1/2) := ⟨(hs.1.trans hst).le, htb.le.trans hb.2⟩
    refine (hanti htI ⟨hb₀.le, hb.2⟩ htb).trans_le (heq (0, t) ⟨le_rfl, htI.1, htI.2⟩ ?_ ht)
    change 0 * t < s^2
    rw [zero_mul]
    exact pow_pos hs.1 2

end FivePointMonotone.Solutions.PhaseDiagram.Domain
