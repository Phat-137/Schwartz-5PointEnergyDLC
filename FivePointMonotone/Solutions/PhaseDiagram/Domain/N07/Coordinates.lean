import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Glue

/-! # Passage from the closed delta interval to the physical boundary arc -/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
open FivePointMonotone.PhaseDiagram.Domain Set
noncomputable section

def Good (r d l : ℝ) : Prop :=
  0 < l ∧ (0 < d →
    (0 < r*d ∧ r*d < 1/2-d ∧ r*d+(1/2-d) < 1/2 ∧
      r*d ≤ 151/1000 ∧ z (r*d,1/2-d) < 33/1000) ∧
    boundaryRoot (r*d,1/2-d) l ∧
    LocalArcSigns (r*d,1/2-d) l ∧ ExteriorArcSigns (r*d,1/2-d) l)

theorem physical_arc {R L : ℝ → ℝ}
    (hR : ContinuousOn R (Icc 0 (3/20)))
    (hL : ContinuousOn L (Icc 0 (3/20)))
    (hmono : StrictAntiOn L (Icc 0 (3/20)))
    (hgood : ∀ d ∈ Icc 0 (3/20), Good (R d) d (L d)) (s : ℝ) :
    ∃ A M : ℝ → ℝ, CertifiedArc s (35/100) (1/2) A M ∧
      A (1/2) = 0 ∧ 0 < M (1/2) := by
  let δ (b : ℝ) : ℝ := 1/2-b
  let A (b : ℝ) : ℝ := R (δ b)*δ b
  let M (b : ℝ) : ℝ := L (δ b)
  have hc : Continuous δ := continuous_const.sub continuous_id
  have hmap : MapsTo δ (Icc (35/100) (1/2)) (Icc 0 (3/20)) := by
    intro b hb
    dsimp [δ]
    constructor <;> linarith only [hb.1,hb.2]
  refine ⟨A,M,⟨(hR.comp hc.continuousOn hmap).mul hc.continuousOn,
    hL.comp hc.continuousOn hmap,?_,?_⟩,?_,?_⟩
  · intro b hb c hc hlt
    exact hmono (hmap hc) (hmap hb) (sub_lt_sub_left hlt (1/2))
  · intro b hb _ htop
    have hd : 0 < δ b := sub_pos.mpr htop
    have he : 1/2-δ b=b := by dsimp [δ]; ring
    have h := (hgood (δ b) (hmap hb)).2 hd
    rw [he] at h
    exact h
  · dsimp [A,δ]
    rw [sub_self,mul_zero]
  · have h := (hgood 0 (by norm_num)).1
    simpa [M,δ] using h

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
