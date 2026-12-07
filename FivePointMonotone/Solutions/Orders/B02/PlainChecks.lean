import FivePointMonotone.Solutions.Orders.B02.Plain.FirstSeven
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch08
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch09
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch10
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch11
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch12
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch13
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch14
import FivePointMonotone.Solutions.Orders.B02.TwoChecks
import FivePointMonotone.Solutions.Orders.B02.Guards

namespace FivePointMonotone.Solutions.Orders.Batches.Fast

open OrderCertificate

/-- The original list of packets is the concatenation of the two checked ranges. -/
private lemma split_packets : batchParts = firstPackets ++ laterPackets := rfl

private lemma laterCounts : (laterPackets.map fun ws => (selected ws).length).sum = 247 ∧
    (laterPackets.map fun ws => ((selected ws).map fun w => w.claims.size).sum).sum = 1395 := by
  simp only [laterPackets,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    part08.1,part08.2.1,part09.1,part09.2.1,part10.1,part10.2.1,part11.1,part11.2.1,
    part12.1,part12.2.1,part13.1,part13.2.1,part14.1,part14.2.1]
  decide

theorem counts : (batchParts.map fun ws => (selected ws).length).sum = 481 ∧
    (batchParts.map fun ws => ((selected ws).map fun w => w.claims.size).sum).sum = 4613 := by
  simp only [split_packets,List.map_append,List.sum_append,firstSevenCounts.1,
    firstSevenCounts.2,laterCounts.1,laterCounts.2]
  decide

theorem laterSeven : ∀ ws ∈ laterPackets, ∀ w ∈ selected ws, PositiveResidual w := by
  simp only [laterPackets,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨part08.2.2,part09.2.2,part10.2.2,part11.2.2,part12.2.2,part13.2.2,part14.2.2⟩

theorem complete : ∀ ws ∈ batchParts, ∀ w ∈ ws.toList, w.model.three = true →
    w.model.geometry = false → PositiveResidual w := by
  intro ws hs w hw ht hg
  have h : w ∈ selected ws := List.mem_filter.mpr ⟨hw,by simp [ht,hg]⟩
  rw [split_packets,List.mem_append] at hs
  exact hs.elim (fun h₁ => firstSeven ws h₁ w h) (fun h₂ => laterSeven ws h₂ w h)

/-- An unconditional result about the original checker on the typed
witnesses, including its model guard, multiplier checks and all claims. -/
theorem accepted : ∀ ws ∈ batchParts, ∀ w ∈ ws.toList, w.model.three = true → w.model.geometry = false →
    approvedModel w.model = true ∧ checkWitness w = true := by
  intro ws hs w hw ht hg
  exact accept_of_residual hs hw (complete ws hs w hw ht hg)

/-- The remaining typed witnesses use both three factors and additional
geometric inequalities. Keep every original model and every multiplier. -/
def GeometricResiduals : Prop :=
  ∀ ws ∈ batchParts, ∀ w ∈ ws.toList, w.model.three = true →
    w.model.geometry = true → PositiveResidual w

theorem reduced : Residuals ↔ GeometricResiduals :=
  Two.reduced.trans (three_residuals_iff_geometry laterSeven)

end FivePointMonotone.Solutions.Orders.Batches.Fast
