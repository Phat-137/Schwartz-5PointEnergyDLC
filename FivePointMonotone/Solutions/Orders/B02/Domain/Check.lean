import FivePointMonotone.Solutions.Orders.B02.Data
import FivePointMonotone.Solutions.Orders.B02.Hints

namespace FivePointMonotone.Solutions.Orders.Batches

open OrderCertificate

/-- Check the submitted ranks and the model restrictions in their chosen orientation. -/
def within (m : Model) (p : Claim) : Bool :=
  p.ranks.size == 10 && p.ranks.all (· < 10) && supportedClaim m (oriented p)

def InScope (ws : Array Witness) : Prop :=
  ∀ w ∈ ws.toList, ∀ p ∈ w.claims.toList, within w.model p = true

private def claimRange (w : Witness) (a b : ℕ) : Bool :=
  w.claims.all (within w.model) a b

private def witnessRange (ws : Array Witness) (a b : ℕ) : Bool :=
  ws.all (fun w => claimRange w 0 w.claims.size) a b

private lemma joinRanges {α : Type} {xs : Array α} {ok : α → Bool} {a b c : ℕ}
    (left : xs.all ok a b = true) (right : xs.all ok b c = true) :
    xs.all ok a c = true := by
  rw [Array.all_iff_forall] at *
  intro i hi h
  by_cases e : i < b
  · exact left i hi ⟨h.1,e⟩
  · exact right i hi ⟨le_of_not_gt e,h.2⟩

private lemma joinWitnesses {ws : Array Witness} {a b c : ℕ}
    (left : witnessRange ws a b = true) (right : witnessRange ws b c = true) :
    witnessRange ws a c = true :=
  joinRanges left right

private lemma joinClaims {w : Witness} {a b c : ℕ}
    (left : claimRange w a b = true) (right : claimRange w b c = true) :
    claimRange w a c = true :=
  joinRanges left right

private lemma oneWitness {ws : Array Witness} {i k : ℕ}
    (count : ws[i]!.claims.size = k) (checked : claimRange ws[i]! 0 k = true) :
    witnessRange ws i (i+1) = true := by
  unfold witnessRange
  rw [Array.all_iff_forall]
  intro j hj h
  have e : j = i := by omega
  subst j
  rw [← getElem!_pos ws i hj, count]
  exact checked

private lemma inScope {ws : Array Witness} {n k : ℕ}
    (inv : Inventory ws n k) (checked : witnessRange ws 0 n = true) : InScope ws := by
  have wOK : ws.all (fun w => claimRange w 0 w.claims.size) = true := by
    unfold witnessRange at checked
    rwa [← inv.1] at checked
  intro w hw p hp
  have pOK : w.claims.all (within w.model) = true :=
    Array.all_eq_true'.mp wOK w (List.mem_toArray.mpr hw)
  exact Array.all_eq_true'.mp pOK p (List.mem_toArray.mpr hp)

open Lean Elab Tactic in
private partial def scanClaims (a b : Nat) : TacticM Unit := do
  if b - a ≤ 32 then
    evalTactic (← `(tactic| decide +kernel))
  else
    let mid := (a + b) / 2
    evalTactic (← `(tactic| refine joinClaims (b := $(Syntax.mkNumLit (toString mid))) ?_ ?_))
    scanClaims a mid
    scanClaims mid b

open Lean Elab Tactic in
private partial def scanWitnesses (counts : Array Nat) (a b : Nat) : TacticM Unit := do
  let claimCount := (counts.extract a b).foldl (· + ·) 0
  if claimCount ≤ 32 then
    evalTactic (← `(tactic| decide +kernel))
  else if b = a + 1 then
    evalTactic (← `(tactic| refine oneWitness (k := $(Syntax.mkNumLit (toString claimCount))) (by decide +kernel) ?_))
    scanClaims 0 claimCount
  else
    let mid := (a + b) / 2
    evalTactic (← `(tactic| refine joinWitnesses (b := $(Syntax.mkNumLit (toString mid))) ?_ ?_))
    scanWitnesses counts a mid
    scanWitnesses counts mid b

/- Split within a witness only when it has many claims. The elaborator
proposes bounds and the kernel checks every range against the actual arrays. -/
open Lean Elab Tactic in
elab "scan_scope " ws:ident : tactic => do
  let counts ← runTermElab (Hints.claimCounts ws)
  scanWitnesses counts 0 counts.size

/-- Check one registered packet independently, using its accepted inventory. -/
macro "certify_scope " result:ident " from " ws:ident " using " inventory:ident : command =>
  `(set_option Elab.async false in
    set_option maxRecDepth 8192 in
    set_option maxHeartbeats 240000000 in
    theorem $result : InScope $ws := by
      apply inScope $inventory
      scan_scope $ws)

end FivePointMonotone.Solutions.Orders.Batches
