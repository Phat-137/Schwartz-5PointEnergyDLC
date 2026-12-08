import FivePointMonotone.TaskStatements.Coverage

namespace FivePointMonotone.Solutions.Orders.Batches.Hints
open Lean Meta

/- Read only the model and multipliers from the shared quotation. A hint
never supplies a proof. Every checkpoint is checked against the original
array by kernel reduction, including its index and the sign of each weight. -/
private def entries (a : Expr) : MetaM (Array Expr) := do
  let list (e : Expr) : MetaM (Array Expr) := do
    let some xs ← getListLit? e | throwError "expected a list of quoted entries"
    return xs
  let_expr Array.mk _ l := a | throwError "expected a quoted array"
  let_expr List.flatten _ blocks := l | list l
  return (← (← list blocks).mapM list).flatten

private def nat (e : Expr) : MetaM Nat := do
  let some n ← getNatValue? e | throwError "expected a natural number"
  return n

private def rank (e : Expr) : MetaM (Array Nat) := do
  (← entries e).mapM nat

private def flag (e : Expr) : MetaM Bool := do
  if e.isConstOf ``Bool.true then return true
  if e.isConstOf ``Bool.false then return false
  throwError "expected a Boolean"

private def opt {α : Type} (f : Expr → MetaM α) (e : Expr) : MetaM (Option α) := do
  if e.isAppOf ``Option.none then return none
  let_expr Option.some _ x := e | throwError "expected an optional argument"
  return some (← f x)

private def weight (e : Expr) : MetaM Entry := do
  let_expr Prod.mk _ _ i v := e | throwError "expected a multiplier"
  let some k ← getIntValue? v | throwError "expected an integer"
  return (← nat i,k)

def input (src : Ident) (j : Nat) : Elab.Term.TermElabM (Model × Array Entry) := do
  let n ← Elab.realizeGlobalConstNoOverloadWithInfo src
  let some a := (← getConstInfo n).value? | throwErrorAt src "expected a batch declaration"
  let some e := (← entries a)[j]? | throwErrorAt src "witness index out of range"
  let_expr Witness.mk _ m ws _ := e | throwError "expected a witness"
  let_expr Model.mk masks t g gram p q fixed strong := m | throwError "expected a model"
  let model : Model := ⟨← rank masks, ← flag t, ← flag g, ← flag gram, ← nat p, ← nat q,
    ← opt rank fixed, ← opt nat strong⟩
  return (model, ← (← entries ws).mapM fun w => weight w)

def claimCounts (src : Ident) : Elab.Term.TermElabM (Array Nat) := do
  let n ← Elab.realizeGlobalConstNoOverloadWithInfo src
  let some a := (← getConstInfo n).value? | throwErrorAt src "expected a batch declaration"
  (← entries a).mapM fun e => do
    let_expr Witness.mk _ _ _ cs := e | throwError "expected a witness"
    return (← entries cs).size

/-- The interpreter advances through the sorted multipliers and the matching
row suffix once. Callers check each proposed state against the input in Lean. -/
def checkpoints {α : Type} (weights : Array Entry) (endsAt : Array Nat)
    (rows : List Row) (start : α)
    (walk : List Entry → Nat → List Row → α → Option α) : Option (Array α) := do
  let mut rows := rows
  let mut remaining := weights.toList
  let mut offset := 0
  let mut rowOffset := 0
  let mut state := start
  let mut states := #[]
  for stop in endsAt do
    if stop ≤ offset || weights.size < stop then return ← none
    let count := stop - offset
    let segment := remaining.take count
    state ← walk segment rowOffset rows state
    let nextRow := segment.foldl (fun _ e => e.1 + 1) rowOffset
    rows := rows.drop (nextRow - rowOffset)
    remaining := remaining.drop count
    offset := stop
    rowOffset := nextRow
    states := states.push state
  return states

end FivePointMonotone.Solutions.Orders.Batches.Hints
