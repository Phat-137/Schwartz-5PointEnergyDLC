import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.BoxesCore

/-! # Finite interval checks for a chain of adjoining charts -/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc

def link (c e : Cell) : Bool :=
  decide (c.b + c.d = e.b - e.d) && checkTransfer c e

def links : List Cell → Bool
  | [] => true
  | [_] => true
  | c :: e :: cs => link c e && links (e :: cs)

def checkChain (test : Cell → Bool) (lo hi : ℤ) (cs : List Cell) : Bool :=
  decide (cs.head?.map (fun c => c.b - c.d) = some lo) &&
  decide (cs.getLast?.map (fun c => c.b + c.d) = some hi) &&
  cs.all (fun c => core c && test c) && links cs

end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
