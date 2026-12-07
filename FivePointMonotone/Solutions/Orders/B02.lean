import FivePointMonotone.Solutions.Orders.B02.PacketChecks

namespace FivePointMonotone.Solutions.Orders

open OrderCertificate
open Batches

theorem b02_iff : AllBatchesAccepted ↔ Residuals := by
  simp only [Residuals,batchParts,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true]
  constructor
  · intro h
    exact ⟨
    (batch_iff inventory01 scope01).mp h.accepted01,
    (batch_iff inventory02 scope02).mp h.accepted02,
    (batch_iff inventory03 scope03).mp h.accepted03,
    (batch_iff inventory04 scope04).mp h.accepted04,
    (batch_iff inventory05 scope05).mp h.accepted05,
    (batch_iff inventory06 scope06).mp h.accepted06,
    (batch_iff inventory07 scope07).mp h.accepted07,
    (batch_iff inventory08 scope08).mp h.accepted08,
    (batch_iff inventory09 scope09).mp h.accepted09,
    (batch_iff inventory10 scope10).mp h.accepted10,
    (batch_iff inventory11 scope11).mp h.accepted11,
    (batch_iff inventory12 scope12).mp h.accepted12,
    (batch_iff inventory13 scope13).mp h.accepted13,
    (batch_iff inventory14 scope14).mp h.accepted14⟩
  · rintro ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14⟩
    exact ⟨
    (batch_iff inventory01 scope01).mpr h01,
    (batch_iff inventory02 scope02).mpr h02,
    (batch_iff inventory03 scope03).mpr h03,
    (batch_iff inventory04 scope04).mpr h04,
    (batch_iff inventory05 scope05).mpr h05,
    (batch_iff inventory06 scope06).mpr h06,
    (batch_iff inventory07 scope07).mpr h07,
    (batch_iff inventory08 scope08).mpr h08,
    (batch_iff inventory09 scope09).mpr h09,
    (batch_iff inventory10 scope10).mpr h10,
    (batch_iff inventory11 scope11).mpr h11,
    (batch_iff inventory12 scope12).mpr h12,
    (batch_iff inventory13 scope13).mpr h13,
    (batch_iff inventory14 scope14).mpr h14⟩

theorem b02_three : AllBatchesAccepted ↔ ThreeFactorResiduals :=
  b02_iff.trans Two.reduced

/-- After the two-factor and plain three-factor checks, only triples
with geometric inequalities remain, in the original fourteen arrays. -/
theorem b02_geometric : AllBatchesAccepted ↔ Fast.GeometricResiduals :=
  b02_iff.trans Fast.reduced

theorem b02_conditional (arithmetic : ThreeFactorResiduals) : AllBatchesAccepted :=
  b02_three.mpr arithmetic

/-- Splitting by packet leaves precisely the as yet unaccounted
strengthened witnesses of the fourth array. -/
theorem b02_rest04 : AllBatchesAccepted ↔ Reinforced.Residuals04 :=
  b02_three.trans Packets.iff_rest04

/-- A second assembly, first splitting across all packets by model. -/
theorem b02_by_model (h : Reinforced.Residuals04) : AllBatchesAccepted :=
  b02_iff.mpr (Ordinary.reduced.mpr (Reinforced.by_model h))

end FivePointMonotone.Solutions.Orders
