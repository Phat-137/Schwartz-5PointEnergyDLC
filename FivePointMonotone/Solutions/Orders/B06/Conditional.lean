import FivePointMonotone.TaskStatements.OrderCoverageIndex

namespace FivePointMonotone.Solutions.Orders

open OrderCertificate

lemma accepted_witnesses (hb : AllBatchesAccepted) :
    ∀ ws ∈ batchParts, ∀ w ∈ ws.toList, approvedModel w.model = true ∧ checkWitness w = true := by
  intro ws hws
  dsimp only [batchParts] at hws
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hws
  rcases hws with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hb.accepted01.2.2
  · exact hb.accepted02.2.2
  · exact hb.accepted03.2.2
  · exact hb.accepted04.2.2
  · exact hb.accepted05.2.2
  · exact hb.accepted06.2.2
  · exact hb.accepted07.2.2
  · exact hb.accepted08.2.2
  · exact hb.accepted09.2.2
  · exact hb.accepted10.2.2
  · exact hb.accepted11.2.2
  · exact hb.accepted12.2.2
  · exact hb.accepted13.2.2
  · exact hb.accepted14.2.2

/-- Pure mathematical coverage theorem from the decoded `B01` and `B02` specifications. -/
theorem b06_of_index (h_claims : CandidateClaimsComplete) (h_idx : EnumerationComplete)
    (h_batches : AllBatchesAccepted) :
    CoverageComplete := by
  intro q h_elig
  have hq_mem : q ∈ candidateList := (h_idx.2.2 q).mp h_elig
  obtain ⟨ws, hws, w, hw, c, hc, hcr⟩ := h_claims q hq_mem
  obtain ⟨happ, hchk⟩ := accepted_witnesses h_batches ws hws w hw
  exact ⟨ws, hws, w, hw, happ, hchk, c, hc, hcr⟩

end FivePointMonotone.Solutions.Orders
