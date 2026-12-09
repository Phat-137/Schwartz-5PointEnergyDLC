import FivePointMonotone.Solutions.PhaseDiagram.Domain.N10.Polynomial

/-! Parameter ranges used by the two polynomial tests. -/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N10
open Set
noncomputable section

structure Parameters (b : Tile) (u k V ρ C q : ℝ) : Prop where
  tile : b = loTile ∨ b = hiTile
  U : u ∈ Icc (99/100) 1
  K : k ∈ Icc b.kl b.kh
  slope : V ∈ Icc b.vl b.vh
  weight : ρ ∈ Icc b.rl b.rh
  top : C ∈ Icc 0 b.C
  Q : q ∈ Icc 5 b.Q
  X : q - 1/(2*k) ≤ b.X

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N10
