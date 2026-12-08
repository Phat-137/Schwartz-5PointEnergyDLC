import FivePointMonotone.TaskStatements.Coverage

namespace FivePointMonotone.OrderCertificate

def CandidateClaimsComplete : Prop :=
  ∀ q ∈ candidateList,
    ∃ ws ∈ batchParts, ∃ w ∈ ws.toList, ∃ c ∈ w.claims.toList, c.ranks = q

end FivePointMonotone.OrderCertificate
