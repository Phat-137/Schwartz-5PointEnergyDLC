import FivePointMonotone.Solutions.Orders.B02.Core
import FivePointMonotone.Solutions.Orders.B02.Domain

namespace FivePointMonotone.Solutions.Orders.Batches
open OrderCertificate

private lemma packet {ws : Array Witness} {n k : ℕ} (inv : Inventory ws n k)
    (dom : InScope ws) : ∀ w ∈ ws.toList, approvedModel w.model = true ∧
      (checkWitness w = true ↔ PositiveResidual w) := by
  intro w hw
  have h := List.all_eq_true.mp ((Array.all_toList).trans inv.2.2) w hw
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
  exact ⟨h.1,witness_iff h.1 h.2 (dom w hw)⟩

/-- Once a witness is located in the registered data, the only remaining
test is its signed residual and the positive axes for its claims. -/
theorem guards : ∀ ws ∈ batchParts, ∀ w ∈ ws.toList, approvedModel w.model = true ∧
    (checkWitness w = true ↔ PositiveResidual w) := by
  simp only [batchParts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨packet inventory01 scope01,
    packet inventory02 scope02,
    packet inventory03 scope03,
    packet inventory04 scope04,
    packet inventory05 scope05,
    packet inventory06 scope06,
    packet inventory07 scope07,
    packet inventory08 scope08,
    packet inventory09 scope09,
    packet inventory10 scope10,
    packet inventory11 scope11,
    packet inventory12 scope12,
    packet inventory13 scope13,
    packet inventory14 scope14⟩

lemma accept_of_residual {ws : Array Witness} {w : Witness} (hs : ws ∈ batchParts)
    (hw : w ∈ ws.toList) (pos : PositiveResidual w) :
    approvedModel w.model = true ∧ checkWitness w = true := by
  obtain ⟨guard,check⟩ := guards ws hs w hw
  exact ⟨guard,check.mpr pos⟩

end FivePointMonotone.Solutions.Orders.Batches
