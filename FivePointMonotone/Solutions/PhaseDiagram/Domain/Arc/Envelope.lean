import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.SignsCheck

/-!
# The common exterior region

The coordinate w is invariant under continuation of the multiplier.
The bound on the new depth and the product cut the slanted region down
to two rectangles in (x,y). Only the upper rectangle needs the moment
comparison for a negative multiplier.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open Fixed Set

private lemma sign_point (i : ℤ) : Holds (signPoint i) ((i:ℝ)/1000000) := by
  intro _
  simp only [signPoint, S, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  constructor <;> apply le_of_eq <;> ring

theorem envelope_sound {a₀ b β₀ : ℝ} {X Y Q : Box}
    (ha : Holds X a₀) (hb : Holds Y b) (hq : Holds Q β₀) (hc : envelope X Y Q = true)
    {a : ℝ} (haa : a₀ ≤ a) (hcap : a ≤ 143675/1000000) (hz : a*b ≤ 33/1000) :
    (1000*a+500*b-190 ∈ Icc (0:ℝ) 80) ∧ (1000*b-260 ∈ Icc (-80:ℝ) 90) ∧
    (1000*(β₀+2*a₀)+1400*b-660 ∈ Icc (-8:ℝ) 12) ∧
    (1000*b-260 ≤ 60 ∨ 8 ≤ 1000*a+500*b-190) ∧ a < b ∧ b < 1/2 ∧
    (β₀-2*(a-a₀) < 0 → 8/100 ≤ a ∧ 32/100 ≤ b) := by
  simp only [envelope, Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hb₁,hb₂⟩,hx⟩,hxy⟩,hw₁⟩,hw₂⟩,hneg⟩ := hc
  have hlo := (sign_point _).le hb hb₁
  have hhi := hb.le (sign_point _) hb₂
  have hX := (Holds.two.mul ha).add hb
  have hC := hq.add (Holds.two.mul ha)
  have hW := hC.add ((sign_point 1400000).mul hb)
  have hx₀ := (sign_point _).le hX hx
  have hw₀ := (sign_point _).le hW hw₁
  have hw₃ := hW.le (sign_point _) hw₂
  norm_num at hlo hhi hx₀ hw₀ hw₃
  have hb' : 0 < b := by linarith only [hlo]
  refine ⟨⟨by linarith only [hx₀, haa], ?_⟩, ⟨by linarith only [hlo], by linarith only [hhi]⟩,
    ⟨by linarith only [hw₀],by linarith only [hw₃]⟩, ?_, by linarith only [hcap,hlo],
    by linarith only [hhi], ?_⟩
  · rcases le_or_gt b (25/100) with h | h
    · linarith only [hcap,h]
    apply le_of_mul_le_mul_right _ hb'
    have hp := mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 35/100-b by linarith only [hhi])
    nlinarith only [hp,hz,hhi]
  · rcases hxy with h | h
    · have ht := hb.le (sign_point _) h
      norm_num at ht
      exact Or.inl (by linarith only [ht])
    · have ht := (sign_point _).le hX h
      norm_num at ht
      exact Or.inr (by linarith only [ht,haa])
  · intro h
    rcases hneg with (h₁ | h₂) | ⟨h₃,h₄⟩
    · have ht := (sign_point _).le hC h₁
      norm_num at ht
      exfalso
      linarith only [ht,hcap,h]
    · have ht := (sign_point _).le (hC.mul hb) h₂
      norm_num at ht
      exfalso
      nlinarith only [ht,hz,mul_neg_of_neg_of_pos h hb']
    · have ht := (sign_point _).le hb h₃
      have hc' := (sign_point _).le hC h₄
      norm_num at ht hc'
      exact ⟨by linarith only [h,hc'],by linarith only [ht]⟩

end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
