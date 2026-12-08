import FivePointMonotone.Solutions.Orders.B02.Domain.Check

namespace FivePointMonotone.Solutions.Orders

open OrderCertificate

namespace Batches

/-- The remaining arithmetic for one witness. Each claim may use a
different strictly positive coordinate of the same nonnegative residual. -/
private def positive (s : System) (r : Array ℤ) : Array Axis :=
  (Array.range s.axes.size).filterMap fun i =>
    if r[i]! > (0 : ℤ) then some s.axes[i]! else none

private lemma active_iff (s : System) (r : Array ℤ) (q : RankOrder) :
    (positive s r).any (axisActive q) = true ↔
      ∃ i < s.axes.size, 0 < r[i]! ∧ axisActive q (s.axes[i]!) = true := by
  rw [Array.any_eq_true']
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨i,hi,he⟩ := Array.mem_filterMap.mp ha
    split at he
    · rename_i pos
      obtain rfl := Option.some.inj he
      exact ⟨i,Array.mem_range.mp hi,pos,h⟩
    · contradiction
  · rintro ⟨i,hi,hp,h⟩
    refine ⟨s.axes[i]!,Array.mem_filterMap.mpr ⟨i,Array.mem_range.mpr hi,?_⟩,h⟩
    exact ite_eq_left hp

private lemma claim_eq {m : Model} {p : Claim} (h : within m p = true) (a : Array Axis) :
    checkClaim m a p = a.any (axisActive (oriented p)) := by
  simp only [within,supportedClaim,validRank,Bool.and_eq_true] at h
  obtain ⟨⟨sz,lt⟩,⟨⟨_,sorted⟩,allowed⟩,fix⟩ := h
  have no : (p.ranks.size != 10 || !p.ranks.all (· < 10)) = false := by
    simp only [lt,Bool.not_true,Bool.or_false]
    simp [beq_iff_eq.mp sz]
  have masks : (!sortedMasks (chain (oriented p)) ||
      !(chain (oriented p)).all m.allowed.contains) = false := by
    simp only [sorted,allowed,Bool.not_true,Bool.or_self]
  unfold checkClaim
  dsimp only
  simp only [no,Bool.false_eq_true,↓reduceIte]
  cases e : m.fixed with
  | none => simp only [masks,Bool.false_eq_true,↓reduceIte]; rfl
  | some v =>
    simp only [e,beq_iff_eq] at fix
    have good : (oriented p != v) = false := by simp [fix]
    simp only [good,masks,Bool.false_eq_true,↓reduceIte]
    rfl

theorem witness_iff {w : Witness} (ok : approvedModel w.model = true)
    (ne : w.claims.isEmpty = false)
    (dom : ∀ p ∈ w.claims.toList, within w.model p = true) :
    checkWitness w = true ↔ PositiveResidual w := by
  simp only [approvedModel,Bool.and_eq_true] at ok
  have valid := ok.1
  let s := buildSystem w.model
  have start : checkWitness w =
      match replayResidual s.axes.size s.eqs s.ineqs w.multipliers with
      | none => false
      | some r => if !r.all (· ≥ 0) then false
          else w.claims.all (checkClaim w.model (positive s r)) := by
    unfold checkWitness
    dsimp only
    simp only [valid,ne,Bool.not_true,Bool.or_self,Bool.false_eq_true,↓reduceIte]
    cases replayResidual (buildSystem w.model).axes.size (buildSystem w.model).eqs
      (buildSystem w.model).ineqs w.multipliers <;> simp only [s] <;> rfl
  rw [start]
  unfold PositiveResidual
  change _ ↔ ∃ r, replayResidual s.axes.size s.eqs s.ineqs w.multipliers = some r ∧ _
  cases e : replayResidual s.axes.size s.eqs s.ineqs w.multipliers with
  | none => simp
  | some r =>
    have sign : r.all (· ≥ 0) = true ↔ ∀ z ∈ r.toList, 0 ≤ z := by
      simp only [← Array.all_toList,List.all_eq_true,decide_eq_true_eq,ge_iff_le]
    have support : w.claims.all (checkClaim w.model (positive s r)) = true ↔
        ∀ p ∈ w.claims.toList, ∃ i < s.axes.size, 0 < r[i]! ∧
          axisActive (oriented p) (s.axes[i]!) = true := by
      rw [← Array.all_toList,List.all_eq_true]
      exact forall_congr' fun p => forall_congr' fun hp => by
        rw [claim_eq (dom p hp),active_iff]
    simp only [Option.some.injEq,exists_eq_left']
    rw [← sign]
    cases hz : r.all (· ≥ 0)
    · simp
    · simpa only [Bool.not_true,Bool.false_eq_true,↓reduceIte,true_and,eq_self] using support

/-- The two kernel-checked parts of a batch discharge all non-arithmetic
tests. The equivalence also lets an accepted batch justify its residuals. -/
theorem batch_iff {ws : Array Witness} {n k : ℕ}
    (inv : Inventory ws n k) (dom : InScope ws) :
    BatchSpec ws n k ↔ ∀ w ∈ ws.toList, PositiveResidual w := by
  simp only [BatchSpec,inv.1,inv.2.1,eq_self,true_and]
  refine forall_congr' fun w => forall_congr' fun hw => ?_
  have h := List.all_eq_true.mp ((Array.all_toList).trans inv.2.2) w hw
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨ok,ne⟩ := h
  simp only [witness_iff ok ne (dom w hw),ok,eq_self,true_and]

/-- Both totals follow from the individual inventories. -/
theorem totals : (batchParts.map Array.size).sum = 1731 ∧
    (batchParts.map fun ws => (ws.toList.map fun w => w.claims.size).sum).sum = 15850 := by
  simp only [batchParts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    inventory01.1,inventory01.2.1, inventory02.1,inventory02.2.1, inventory03.1,inventory03.2.1,
    inventory04.1,inventory04.2.1, inventory05.1,inventory05.2.1, inventory06.1,inventory06.2.1,
    inventory07.1,inventory07.2.1, inventory08.1,inventory08.2.1, inventory09.1,inventory09.2.1,
    inventory10.1,inventory10.2.1, inventory11.1,inventory11.2.1, inventory12.1,inventory12.2.1,
    inventory13.1,inventory13.2.1, inventory14.1,inventory14.2.1]
  decide

def Residuals : Prop := ∀ ws ∈ batchParts, ∀ w ∈ ws.toList, PositiveResidual w

end Batches
end FivePointMonotone.Solutions.Orders
