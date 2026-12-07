import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free01
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free02
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free03
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free04
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free05
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free06
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free07
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free08
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free09
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free10
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free11
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free12
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free13
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free14
import FivePointMonotone.Solutions.Orders.B02.Guards

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

theorem freeCounts : (batchParts.map fun ws => (selected false ws).length).sum = 37 ∧
    (batchParts.map fun ws => ((selected false ws).map fun w => w.claims.size).sum).sum = 4241 := by
  simp only [batchParts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    free01.1,free01.2.1,
    free02.1,free02.2.1,
    free03.1,free03.2.1,
    free04.1,free04.2.1,
    free05.1,free05.2.1,
    free06.1,free06.2.1,
    free07.1,free07.2.1,
    free08.1,free08.2.1,
    free09.1,free09.2.1,
    free10.1,free10.2.1,
    free11.1,free11.2.1,
    free12.1,free12.2.1,
    free13.1,free13.2.1,
    free14.1,free14.2.1]
  decide

/-- All 37 witnesses work for any list of orders, provided each order
hits at least one nonempty proper prefix from its allowed masks. -/
theorem freeOnCuts : ∀ ws ∈ batchParts, ∀ w ∈ selected false ws, Endpoints.OnCuts w := by
  simp only [batchParts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free01_onCuts, free02_onCuts, free03_onCuts, free04_onCuts,
    free05_onCuts, free06_onCuts, free07_onCuts, free08_onCuts,
    free09_onCuts, free10_onCuts, free11_onCuts, free12_onCuts,
    free13_onCuts, free14_onCuts⟩

/-- The original checker also accepts new claims. It suffices that their
oriented orders are supported and have at least two distinct edge ranks.
No membership in the candidate table is needed. -/
theorem freeReuse (ws : Array Witness) (hs : ws ∈ batchParts)
    (w : Witness) (hw : w ∈ selected false ws)
    (cs : Array Claim) (ne : cs.isEmpty = false)
    (dom : ∀ p ∈ cs.toList, within w.model p = true)
    (distinct : ∀ p ∈ cs.toList, ∃ i < 10, ∃ j < 10, (oriented p)[i]! < (oriented p)[j]!) :
    approvedModel w.model = true ∧ checkWitness { w with «claims» := cs } = true := by
  have ok := (guards ws hs w (List.mem_filter.mp hw).1).1
  refine ⟨ok,(witness_iff (w := { w with «claims» := cs }) ok ne dom).mpr ?_⟩
  apply freeOnCuts ws hs w hw cs
  intro p hp
  obtain ⟨i,hi,j,hj,lt⟩ := distinct p hp
  exact Endpoints.hasCut_of_lt (Bool.and_eq_true_iff.mp (dom p hp)).2 hi hj lt

theorem freeComplete : ∀ ws ∈ batchParts, ∀ w ∈ ws.toList, w.model.three = true →
    w.model.geometry = true → w.model.strong = none → w.model.fixed.isSome = false →
    PositiveResidual w := by
  simp only [batchParts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨passes free01,
    passes free02,
    passes free03,
    passes free04,
    passes free05,
    passes free06,
    passes free07,
    passes free08,
    passes free09,
    passes free10,
    passes free11,
    passes free12,
    passes free13,
    passes free14⟩

theorem freeAccepted : ∀ ws ∈ batchParts, ∀ w ∈ ws.toList, w.model.three = true →
    w.model.geometry = true → w.model.strong = none → w.model.fixed.isSome = false →
    approvedModel w.model = true ∧ checkWitness w = true := by
  intro ws hs w hw ht hg hq ho
  exact accept_of_residual hs hw (freeComplete ws hs w hw ht hg hq ho)

end FivePointMonotone.Solutions.Orders.Batches.Ordinary
