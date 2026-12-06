import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.Solutions.Orders

open Lean
open FivePointMonotone
open FivePointMonotone.OrderCertificate

/-- Specification of the canonical 15,850-row table after JSON decoding (`B01`). -/
def IndexSpec (qs : List RankOrder) : Prop :=
  qs.Nodup ∧ qs.length = 15850 ∧ ∀ q : RankOrder, eligible q = true ↔ q ∈ qs

/-- Specification of a single decoded witness batch (`B02`). -/
def BatchSpec (ws : Array Witness) (n k : ℕ) : Prop :=
  ws.size = n ∧ (ws.toList.map fun w => w.claims.size).sum = k ∧
    ∀ w ∈ ws.toList, approvedModel w.model = true ∧ checkWitness w = true

/-- Specification of full candidate coverage by decoded witness batches (`B06`). -/
def CoverageSpec (parts : List (Array Witness)) : Prop :=
  ∀ q : RankOrder, eligible q = true →
    ∃ ws ∈ parts, ∃ w ∈ ws.toList, approvedModel w.model = true ∧
      checkWitness w = true ∧ ∃ c ∈ w.claims.toList, c.ranks = q

theorem index_iff {qs : List RankOrder} (h : decodeIndex candidateText = .ok qs) :
    EnumerationComplete ↔ IndexSpec qs := by
  simp [EnumerationComplete, h, IndexSpec]

theorem batch_iff {s : String} {ws : Array Witness} (h : decodeBatch s = .ok ws) (n k : ℕ) :
    BatchAcceptance s n k ↔ BatchSpec ws n k := by
  simp [BatchAcceptance, h, BatchSpec]

theorem coverage_iff {ss : List String} {parts : List (Array Witness)}
    (h : List.map decodeBatch ss = List.map Except.ok parts) :
    CoverageBy ss ↔ CoverageSpec parts := by
  have hi : Function.Injective (Except.ok : Array Witness → Except String (Array Witness)) :=
    fun _ _ e => by cases e; rfl
  have hm := List.map_injective_iff.mpr hi
  constructor
  · rintro ⟨ps, hps, hc⟩
    exact hm (hps.symm.trans h) ▸ (show CoverageSpec ps from hc)
  · exact fun hc => ⟨parts, h, hc⟩

section Quoting

private def quoteFastArray {α : Type} [ToExpr α] (xs : Array α) : Expr :=
  let elemTy := toTypeExpr α
  if xs.size ≤ 64 then
    mkApp2 (mkConst ``Array.mk [.zero]) elemTy (toExpr xs.toList)
  else
    let nBlocks := (xs.size + 63) / 64
    let blocks : List (List α) := (List.range nBlocks).map fun i =>
      (xs.extract (64 * i) (min xs.size (64 * (i + 1)))).toList
    let flatList := mkApp2 (mkConst ``List.flatten [.zero]) elemTy (toExpr blocks)
    mkApp2 (mkConst ``Array.mk [.zero]) elemTy flatList

private def quoteFastList {α : Type} [ToExpr α] (xs : List α) : Expr :=
  let a := xs.toArray
  let elemTy := toTypeExpr α
  if a.size ≤ 128 then
    toExpr xs
  else
    let nBlocks := (a.size + 127) / 128
    let blocks : List (List α) := (List.range nBlocks).map fun i =>
      (a.extract (128 * i) (min a.size (128 * (i + 1)))).toList
    mkApp2 (mkConst ``List.flatten [.zero]) elemTy (toExpr blocks)

local instance (priority := 2000) {α : Type} [ToExpr α] : ToExpr (Array α) where
  toTypeExpr := mkApp (mkConst ``Array [.zero]) (toTypeExpr α)
  toExpr := quoteFastArray

deriving instance Lean.ToExpr for FivePointMonotone.Model
deriving instance Lean.ToExpr for FivePointMonotone.Claim
deriving instance Lean.ToExpr for FivePointMonotone.Witness

private def elabStringInput (stx : Syntax) : Elab.Term.TermElabM String := do
  let .lit (.strVal s) ← Elab.Term.elabTerm stx (some (mkConst ``String))
    | throwErrorAt stx "expected a string literal or include_str"
  return s

elab "orderIndexData% " s:term:max : term => do
  let qs ← IO.ofExcept (decodeIndex (← elabStringInput s))
  return quoteFastList qs

elab "orderBatchData% " s:term:max : term => do
  let ws ← IO.ofExcept (decodeBatch (← elabStringInput s))
  return quoteFastArray ws

end Quoting

end FivePointMonotone.Solutions.Orders
