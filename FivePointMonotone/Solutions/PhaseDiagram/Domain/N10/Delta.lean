import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.Mean
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.Profile
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The radial residual decreases along the soft branch. Its value at the
stable endpoint suffices to control the whole range of depths. -/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N10
open FivePointMonotone.PhaseDiagram.Domain Set Fixed
noncomputable section

private def rate (s l r : ℝ) : ℝ :=
  (r*s-l)*gaussian l (-s) - 2*(gaussian l (s^2) + gaussian l (2*s^2-1)) -
    2*s*((-r*s^2+2*l*s)*gaussian l (s^2) +
      (-r*(2*s^2-1)+4*l*s)*gaussian l (2*s^2-1))

private lemma rate_deriv {s r : ℝ} {L : ℝ → ℝ} (hd : HasDerivAt L (-r) s) :
    HasDerivAt (fun t => radial t (L t)) (rate s (L s) r) s := by
  have h := hasDerivAt_id' s
  have d := h.fun_pow 2
  have h₁ := (hd.fun_mul h.fun_neg).exp
  have h₂ := (hd.fun_mul d).exp
  have h₃ := (hd.fun_mul ((d.const_mul 2).sub_const 1)).exp
  refine (h₁.fun_sub ((h.const_mul 2).fun_mul (h₂.fun_add h₃))).congr_deriv ?_
  simp only [rate, gaussian, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private def rateBox (a b c : Box) : Box :=
  let t := a.pow 2
  let v := 2*t-1
  let P := (b*t).exp
  let Q := (b*v).exp
  (c*a-b)*(b*(-a)).exp - 2*(P+Q) - 2*a*((-c*t+2*b*a)*P+(-c*v+4*b*a)*Q)

private lemma hold_rate {a b c : Box} {s l r : ℝ} (hs : Holds a s) (hl : Holds b l)
    (hr : Holds c r) : Holds (rateBox a b c) (rate s l r) := by
  have h4 : Holds 4 4 := by change Holds (Box.lit 4) _; simpa using Holds.num 4
  have t := hs.pow 2
  have v := (Holds.two.mul t).sub Holds.one
  have P := (hl.mul t).exp
  have Q := (hl.mul v).exp
  exact ((((hr.mul hs).sub hl).mul (hl.mul hs.neg).exp).sub (Holds.two.mul (P.add Q))).sub
    ((Holds.two.mul hs).mul ((((hr.neg.mul t).add ((Holds.two.mul hl).mul hs)).mul P).add
      (((hr.neg.mul v).add ((h4.mul hl).mul hs)).mul Q)))

private lemma bounds {s : ℝ} {L : ℝ → ℝ} (hL : softDiagonalProfile L)
    (hs : s ∈ Icc (143/1000) (158/1000)) (hs' : s < 158/1000) :
    L s ∈ Icc (6:ℝ) 7 ∧ rate s (L s) (N09.slope s (s*L s)) < 0 ∧
    HasDerivAt (fun t => radial t (L t)) (rate s (L s) (N09.slope s (s*L s))) s := by
  obtain ⟨hu,hd⟩ := N09.profile_deriv hL hs hs'
  have hs₀ : 0 < s := by linarith only [hs.1]
  have ha := Holds.input (143*10^23) (158*10^23) hs (by norm_num [S]) (by norm_num [S])
  have hb := Holds.input (99*10^24) S hu (by norm_num [S]) (by norm_num [S])
  have hl := hb.div ha
  rw [mul_div_cancel_left₀ _ hs₀.ne'] at hl
  have h6 : Holds 6 6 := by change Holds (Box.lit 6) _; simpa using Holds.num 6
  have h7 : Holds 7 7 := by change Holds (Box.lit 7) _; simpa using Holds.num 7
  refine ⟨⟨h6.le hl (by decide +kernel), hl.le h7 (by decide +kernel)⟩, ?_, rate_deriv hd⟩
  exact (hold_rate ha hl (N09.hold_slope ha hb)).negative (by decide +kernel)

theorem radial_nonneg {L : ℝ → ℝ} {s s₀ l₀ : ℝ} (h₀ : stableCritical s₀ l₀)
    (hL : softDiagonalProfile L) (hs : s ∈ Icc (143/1000) s₀) : 0 ≤ radial s (L s) := by
  have hs₀ : 0 < s₀ := by linarith only [h₀.1.1]
  have hs₁ : s₀ < 158/1000 := by linarith only [h₀.1.2]
  have hl := (hL.2 s₀ ⟨hs₀,hs₁.le⟩).2.2.2 l₀ (by linarith only [h₀.2.1.1])
  have hz : radial s₀ (L s₀) = 0 := by rw [← hl.mp h₀.2.2.2]; exact h₀.2.2.1
  rcases hs.2.eq_or_lt with rfl | h
  · exact hz.ge
  have hq (t : ℝ) (ht : t ∈ Icc s s₀) := bounds hL ⟨hs.1.trans ht.1, ht.2.trans hs₁.le⟩
    (ht.2.trans_lt hs₁)
  obtain ⟨x,hx,hv⟩ := exists_hasDerivAt_eq_slope (fun t => radial t (L t))
    (fun t => rate t (L t) (N09.slope t (t*L t))) h
    (fun t ht => (hq t ht).2.2.continuousAt.continuousWithinAt)
    (fun t ht => (hq t (Ioo_subset_Icc_self ht)).2.2)
  have hn := (hq x (Ioo_subset_Icc_self hx)).2.1
  rw [hv, hz, div_lt_iff₀ (sub_pos.mpr h), zero_mul] at hn
  linarith

theorem delta_pos {L : ℝ → ℝ} {s s₀ l₀ : ℝ} {p : Param}
    (h₀ : stableCritical s₀ l₀) (hL : softDiagonalProfile L)
    (hs : s ∈ Icc (143/1000) s₀) (hp : triangle p) (hz : z p < s^2)
    (hf : diagonalGap (L s) s p ≤ 0) : 0 < N09.mean p - s := by
  have h : s < 158/1000 := by linarith only [hs.2,h₀.1.2]
  have hs₀ : 0 < s := by linarith only [hs.1]
  have hL' := (bounds hL ⟨hs.1,h.le⟩ h).1
  exact sub_pos.mpr (N09.mean_gt_of_gap hs₀ (by linarith) hL'.1 hL'.2
    (radial_nonneg h₀ hL hs) (hL.2 _ ⟨hs₀,h.le⟩).2.1 hp hz hf)

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N10
