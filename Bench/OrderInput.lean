import FivePointMonotone.TaskStatements.Orders

/-!
A migration experiment for B01, B02 and B06. Run from the repository root
with `lake env lean Bench/OrderInput.lean` after building the Orders statements.

The current JSON parser is opaque to the kernel even on the empty array.
Move parsing to *input elaboration* and quote only data, never a checker result.
The mathematical obligations below are exactly the ones left after decoding.
This changes where the input is specified. It does not establish a theorem
about the behaviour of Lean's executable JSON parser.
-/

namespace OrderInput
open Lean FivePointMonotone FivePointMonotone.OrderCertificate

def IndexSpec (qs : List RankOrder) : Prop :=
  qs.Nodup ∧ qs.length = 15850 ∧ ∀ q, eligible q = true ↔ q ∈ qs

def BatchSpec (ws : Array Witness) (n k : ℕ) : Prop :=
  ws.size = n ∧ (ws.toList.map fun w => w.claims.size).sum = k ∧
    ∀ w ∈ ws.toList, approvedModel w.model = true ∧ checkWitness w = true

def CoverageSpec (parts : List (Array Witness)) : Prop :=
  ∀ q, eligible q = true →
    ∃ ws ∈ parts, ∃ w ∈ ws.toList, approvedModel w.model = true ∧
      checkWitness w = true ∧ ∃ c ∈ w.claims.toList, c.ranks = q

theorem index_iff {qs} (h : decodeIndex candidateText = .ok qs) :
    EnumerationComplete ↔ IndexSpec qs := by
  simp [EnumerationComplete,h,IndexSpec]

theorem batch_iff {s ws} (h : decodeBatch s = .ok ws) (n k : ℕ) :
    BatchAcceptance s n k ↔ BatchSpec ws n k := by
  simp [BatchAcceptance,h,BatchSpec]

theorem coverage_iff {ss parts} (h : List.map decodeBatch ss = List.map Except.ok parts) :
    CoverageBy ss ↔ CoverageSpec parts := by
  have hi : Function.Injective (Except.ok : Array Witness → Except String (Array Witness)) :=
    fun _ _ e => by cases e; rfl
  have hm := List.map_injective_iff.mpr hi
  constructor
  · rintro ⟨ps,hps,hc⟩
    exact hm (hps.symm.trans h) ▸ (show CoverageSpec ps from hc)
  · exact fun hc => ⟨parts,h,hc⟩

deriving instance Lean.ToExpr for FivePointMonotone.Model
deriving instance Lean.ToExpr for FivePointMonotone.Claim
deriving instance Lean.ToExpr for FivePointMonotone.Witness

private def input (stx : Syntax) : Elab.Term.TermElabM String := do
  let .lit (.strVal s) ← Elab.Term.elabTerm stx (some (mkConst ``String))
    | throwErrorAt stx "expected a string literal or include_str"
  return s

elab "orderIndex% " s:term:max : term => do
  let qs ← IO.ofExcept (decodeIndex (← input s))
  -- Keep the term shallow even for a table with 15850 rows.
  let a := qs.toArray
  let blocks := (List.range ((a.size+127)/128)).map fun i =>
    (a.extract (128*i) (128*(i+1))).toList
  return mkApp2 (mkConst ``List.flatten [.zero]) (toTypeExpr RankOrder) (toExpr blocks)

elab "orderBatch% " s:term:max : term => do
  return toExpr (← IO.ofExcept (decodeBatch (← input s)))

example : orderIndex% "[]" = [] := by rfl
example : orderBatch% "[]" = #[] := by rfl

-- Invalid inputs must fail elaboration, never silently yield an empty table.
example : True := by
  fail_if_success have _ := orderIndex% "[1]"
  fail_if_success have _ := orderBatch% "[{}]"
  fail_if_success have _ := orderBatch% "["
  trivial

set_option maxHeartbeats 4000000 in
noncomputable def keys : List RankOrder := orderIndex% (include_str "../Tasks/Data/order_keys.json")

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def firstBatch : Array Witness := orderBatch% (include_str "../Tasks/B02-01.json")

theorem firstKey : keys.head? = some #[0,1,2,4,2,1,3,3,1,0] := by rfl
set_option maxRecDepth 4096 in
theorem firstName : firstBatch.toList.head?.map Witness.name = some "g0124333321" := by rfl
set_option maxRecDepth 4096 in
theorem firstCount : firstBatch.size = 123 := by rfl
#print axioms index_iff
#print axioms batch_iff
#print axioms coverage_iff
#print axioms firstCount
#print axioms firstKey
#print axioms firstName

end OrderInput
