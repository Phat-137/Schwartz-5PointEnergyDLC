import FivePointMonotone.Solutions.Orders.B02.SignBits
import FivePointMonotone.Solutions.Orders.B02.Endpoints

namespace FivePointMonotone.Solutions.Orders.Batches.Packed
open Triple OrderCertificate Fast.Chunks

/- Checkpoint a signed integer and its absolute bound, without quoting
a dense residual vector. Every checkpoint is checked by kernel reduction. -/

lemma append {d w n : ℕ} {a b : List Entry} {all : List Row} {base : ℕ} {t u z : Total}
    (x : walk d w n a base (all.drop base) t = some u)
    (y : walk d w n b (afterRows a base) (all.drop (afterRows a base)) u = some z) :
    walk d w n (a ++ b) base (all.drop base) t = some z := by
  induction a generalizing base t with
  | nil =>
    change some t = some u at x
    cases x
    exact y
  | cons e a ih =>
    obtain ⟨i,v⟩ := e
    rw [walk] at x
    rw [List.cons_append,walk]
    split at x
    · contradiction
    rename_i ok
    rw [ite_eq_right ok]
    have ib : base ≤ i := by
      simp only [Bool.not_eq_true,Bool.or_eq_false_iff,decide_eq_false_iff_not] at ok
      exact Nat.le_of_not_lt ok.1
    rw [List.drop_drop,Nat.add_sub_of_le ib] at x ⊢
    by_cases hi : i < all.length
    · simp only [List.drop_eq_getElem_cons hi] at x ⊢
      change walk d w n b (afterRows a (i+1)) (all.drop (afterRows a (i+1))) u = some z at y
      split at x
      · rename_i fits
        rw [ite_eq_left fits]
        split at x
        · rename_i eq
          rw [ite_eq_left eq]
          exact ih x y
        · rename_i ie
          rw [ite_eq_right ie]
          split at x
          · rename_i pos
            rw [ite_eq_left pos]
            exact ih x y
          · contradiction
      · contradiction
    · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hi)] at x
      contradiction


def directoryRows (w : Witness) : List Row :=
  let idx := Planes.directory w.model.allowed
  (Ordinary.equations w.model idx).toList ++ (Bands.restrictions w.model idx).toList

def segment (bits : ℕ) (w : Witness) (a b : ℕ) (t : Total) : Option Total :=
  let idx := Planes.directory w.model.allowed
  let ws := w.multipliers.toList
  let base := afterRows (ws.take a) 0
  walk bits (Planes.width w.model) (Ordinary.equations w.model idx).size ((ws.take b).drop a)
    base ((directoryRows w).drop base) t

lemma extend {bits : ℕ} {w : Witness} {a b : ℕ} {u z : Total} (le : a ≤ b)
    (x : segment bits w 0 a start = some u) (y : segment bits w a b u = some z) :
    segment bits w 0 b start = some z := by
  simp only [segment,List.take_zero,List.drop_zero,show afterRows [] 0 = 0 from rfl] at x y ⊢
  have hx := Packed.append (all := directoryRows w) (base := 0) x y
  have eq : (w.multipliers.toList.take a ++ (w.multipliers.toList.take b).drop a) =
      w.multipliers.toList.take b := by
    simpa only [List.take_take,min_eq_left le] using
      List.take_append_drop a (w.multipliers.toList.take b)
  rw [eq] at hx
  exact hx

lemma done {bits : ℕ} {w : Witness} {n : ℕ} {t : Total} (sz : w.multipliers.size = n)
    (h : segment bits w 0 n start = some t) : visit bits w = some t := by
  subst n
  have eq : w.multipliers.toList.take w.multipliers.size = w.multipliers.toList :=
    List.take_of_length_le (by simp)
  simpa [segment,directoryRows,visit,afterRows,eq] using h

/- Advance one cursor through the sorted rows while proposing all checkpoint
values. The kernel independently checks each segment using the directory above. -/
private def checkpoints (bits : ℕ) (m : Model) (weights : Array Entry)
    (endsAt : Array ℕ) : Option (Array Total) :=
  let idx := table (nested m.allowed)
  let a := Planes.eqs m idx.get?
  let c := Planes.ineqs m idx.get?
  Hints.checkpoints weights endsAt (a.toList ++ c.toList) start
    (walk bits (Planes.width m) a.size)

open Lean in
elab "packedTotals% " src:ident j:num bits:num "[" endsAt:num,* "]" : term => do
  let (m, weights) ← Hints.input src j.getNat
  let some values := checkpoints bits.getNat m weights (endsAt.getElems.map (·.getNat))
    | throwErrorAt j "invalid checkpoint range or multiplier"
  return toExpr values

open Lean Elab Command in
elab "geometric_case " out:ident " from " ws:ident j:num " bits " width:num
    " axes " js:term:max " claims " k:num " cuts " "[" endsAt:num,* "]"
    universal:(&"universal")? interior:(&"interior")? : command => do
  let wit ← `($ws[$j]!)
  let name (s : String) := mkIdent (out.getId.appendAfter s)
  let mut prev := Lean.Syntax.mkNumLit "0"
  let mut total ← `(Packed.start)
  let mut last : Option (TSyntax `term) := none
  let bounds := endsAt.getElems
  let values := name "_totals"
  unless bounds.isEmpty do
    elabCommand (← `(private noncomputable def $values : Array Packed.Total :=
      packedTotals% $ws $j $width [$endsAt,*]))
  for i in [:bounds.size] do
    let b := bounds[i]!
    let index := Syntax.mkNumLit (toString i)
    let next := name s!"_total_{b.getNat}"
    let step := name s!"_step_{b.getNat}"
    let full := name s!"_full_{b.getNat}"
    elabCommand (← `(private noncomputable def $next : Packed.Total := $values[$index]!))
    elabCommand (← `(private theorem $step : Packed.segment $width $wit $prev $b $total = some $next := by
      decide +kernel))
    match last with
    | none => last := some (← `($step))
    | some h =>
      elabCommand (← `(private theorem $full : Packed.segment $width $wit 0 $b Packed.start = some $next := by
        exact Packed.extend (by decide) $h $step))
      last := some (← `($full))
    total ← `($next)
    prev := b
  let ar := name "_arithmetic"
  match last with
  | none => elabCommand (← `(private theorem $ar : Packed.test $width $wit $js = true := by
      apply Packed.bitTest_ok
      decide +kernel))
  | some h =>
    elabCommand (← `(private theorem $ar : Packed.test $width $wit $js = true := by
      apply Packed.bitTest_ok
      have run := Packed.done (by decide +kernel) $h
      unfold Packed.bitTest
      rw [run]
      decide +kernel))
  let onCuts := name "_onCuts"
  if universal.isSome then
    let every := name "_any"
    elabCommand (← `(theorem $every (cs : Array Claim) :
        PositiveResidual { $wit with «claims» := cs } := by
      exact Endpoints.any_claims (w := $wit) (by decide +kernel) (by decide +kernel)
        (Packed.checked (by decide +kernel) $ar) (by decide +kernel) cs))
    elabCommand (← `(theorem $onCuts : Endpoints.OnCuts $wit :=
      fun cs _ => $every cs))
    elabCommand (← `(example : ($wit).claims.size = $k := by decide +kernel))
    elabCommand (← `(private theorem $out : PositiveResidual $wit := $every ($wit).claims))
  else
    if interior.isSome then
      elabCommand (← `(theorem $onCuts : Endpoints.OnCuts $wit := by
        exact Endpoints.onCuts (w := $wit) (by decide +kernel) (by decide +kernel)
          (Packed.checked (by decide +kernel) $ar) (by decide +kernel)))
    elabCommand (← `(private theorem $out : PositiveResidual $wit := by
      refine Planes.positive (by decide +kernel) (by decide +kernel)
        (Packed.checked (by decide +kernel) $ar) ?_
      have n : ($wit).claims.size = $k := by decide +kernel
      rw [n]
      scan_axes 0 to $k))

end FivePointMonotone.Solutions.Orders.Batches.Packed
