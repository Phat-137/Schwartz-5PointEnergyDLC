import FivePointMonotone.Solutions.Foundation.F11
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# F-12. The mixed quartic kernel for negative Riesz exponents

The exported witness `K` of `Tasks/Data/sos_witnesses.json` (26 squares and two vanishing
`4 × 4` minors, with `ε = 1/256`) is checked by orbit sums: every monomial of degree at most four
in the ten edge variables is assigned to one of the 29 orbits of `S₅`, and the identity holds as
soon as the orbit sums agree.  The assignment is a table over sorted monomials that also names a
witness permutation for each entry; the kernel checks the table and the integer orbit sums with
`decide +kernel`.  Their soundness is proved below, and F-11 turns the identity into the sharp bound.
-/

namespace FivePointMonotone.Solutions.Foundation

open FivePointMonotone FivePointMonotone.Foundation
open scoped BigOperators

/-! ### Computable layer: integer polynomials in the ten edge variables -/

/-- Polynomials with integer coefficients; a monomial is a list of edge indices `0, …, 9`. -/
abbrev F12Poly := List (ℤ × List ℕ)

/-- Edge index table for `(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)`. -/
def f12eTab : List (List ℕ) :=
  [[0, 0, 1, 2, 3], [0, 0, 4, 5, 6], [1, 4, 0, 7, 8], [2, 5, 7, 0, 9], [3, 6, 8, 9, 0]]

def f12eIdx (i j : ℕ) : ℕ := (f12eTab.getD i []).getD j 0

def f12eA (e : ℕ) : ℕ := [0, 0, 0, 0, 1, 1, 1, 2, 2, 3].getD e 0

def f12eB (e : ℕ) : ℕ := [1, 2, 3, 4, 2, 3, 4, 3, 4, 4].getD e 0

/-- The action of a permutation (given by its values) on edge indices. -/
def f12eactV (v : List ℕ) (e : ℕ) : ℕ := f12eIdx (v.getD (f12eA e) 0) (v.getD (f12eB e) 0)

def f12pmul (P R : F12Poly) : F12Poly :=
  P.flatMap fun p => R.map fun q => (p.1 * q.1, p.2 ++ q.2)

def f12neg (P : F12Poly) : F12Poly := P.map fun p => (-p.1, p.2)

def f12smul (c : ℤ) (P : F12Poly) : F12Poly := P.map fun p => (c * p.1, p.2)

/-- The Gram entry `g i j` for unit-diagonal symmetric `g`. -/
def f12gP (i j : ℕ) : F12Poly := if i = j then [(1, [])] else [(1, [f12eIdx i j])]

def f12crossP (e f : ℕ) : F12Poly :=
  f12pmul (f12gP (f12eA e) (f12eA f)) (f12gP (f12eB e) (f12eB f)) ++
    f12neg (f12pmul (f12gP (f12eA e) (f12eB f)) (f12gP (f12eB e) (f12eA f)))

def f12crossPoly (C : ℕ → F12Poly) : F12Poly :=
  (List.range 10).flatMap fun e => (List.range 10).flatMap fun f =>
    f12pmul (f12pmul (C e) (C f)) (f12crossP e f)

def f12coef (ent : List (ℕ × ℤ × List ℕ)) (k : ℕ) : F12Poly :=
  ent.filterMap fun t => if t.1 = k then some (t.2.1, t.2.2) else none

/-- Leibniz expansion of the `4 × 4` minor with the given rows and columns. -/
def f12perm4 : List (List ℕ × ℤ) :=
  [([0,1,2,3], 1), ([0,1,3,2], -1), ([0,2,1,3], -1), ([0,2,3,1], 1), ([0,3,1,2], 1), ([0,3,2,1], -1),
   ([1,0,2,3], -1), ([1,0,3,2], 1), ([1,2,0,3], 1), ([1,2,3,0], -1), ([1,3,0,2], -1), ([1,3,2,0], 1),
   ([2,0,1,3], 1), ([2,0,3,1], -1), ([2,1,0,3], -1), ([2,1,3,0], 1), ([2,3,0,1], 1), ([2,3,1,0], -1),
   ([3,0,1,2], -1), ([3,0,2,1], 1), ([3,1,0,2], 1), ([3,1,2,0], -1), ([3,2,0,1], -1), ([3,2,1,0], 1)]

def f12minorPoly (rows cols : List ℕ) : F12Poly :=
  f12perm4.flatMap fun p =>
    f12smul p.2 ((List.range 4).foldr (fun i acc =>
      f12pmul (f12gP (rows.getD i 0) (cols.getD (p.1.getD i 0) 0)) acc) [(1, [])])

/-- Rigidity squares `(1 + g₀₁ + g₀₂ + g₀₃ + g₀₄)² + (g₀₁ (g₀₂ - g₁₂))²`. -/
def f12rig : F12Poly :=
  f12pmul [(1, []), (1, [0]), (1, [1]), (1, [2]), (1, [3])]
      [(1, []), (1, [0]), (1, [1]), (1, [2]), (1, [3])] ++
    f12pmul [(1, [0, 1]), (-1, [0, 4])] [(1, [0, 1]), (-1, [0, 4])]

/-- The left side `Σₑ K(2(1+xₑ)) - 252`. -/
def f12lhs : F12Poly :=
  (List.range 10).flatMap (fun e => [(16, [e, e, e, e]), (48, [e, e, e]), (68, [e, e]), (72, [e])]) ++
    [(108, [])]

/-! ### Sorted monomials -/

def f12sort (m : List ℕ) : List ℕ := m.insertionSort (· ≤ ·)

/-! ### The certificate -/

inductive F12Entry
  | sc (w : ℚ) (V : F12Poly)
  | cr (w : ℚ) (ent : List (ℕ × ℤ × List ℕ))
  | mi (w : ℚ) (rows cols : List ℕ) (sign : ℤ)

def F12Entry.weight : F12Entry → ℚ
  | .sc w _ => w
  | .cr w _ => w
  | .mi w _ _ s => w * s

def F12Entry.poly : F12Entry → F12Poly
  | .sc _ V => f12pmul V V
  | .cr _ ent => f12crossPoly (f12coef ent)
  | .mi _ rows cols _ => f12minorPoly rows cols
/-- One representative monomial for each orbit. -/
def f12reps : List (List ℕ) :=
  [[],
   [0],
   [0, 0],
   [0, 1],
   [0, 7],
   [0, 0, 0],
   [0, 0, 1],
   [0, 0, 7],
   [0, 1, 2],
   [0, 1, 4],
   [0, 1, 5],
   [0, 1, 9],
   [0, 0, 0, 0],
   [0, 0, 0, 1],
   [0, 0, 0, 7],
   [0, 0, 1, 1],
   [0, 0, 1, 2],
   [0, 0, 1, 4],
   [0, 0, 1, 5],
   [0, 0, 1, 7],
   [0, 0, 1, 9],
   [0, 0, 7, 7],
   [0, 0, 7, 8],
   [0, 1, 2, 3],
   [0, 1, 2, 4],
   [0, 1, 2, 6],
   [0, 1, 4, 9],
   [0, 1, 5, 7],
   [0, 1, 5, 8]]

/-- The 120 permutations of `Fin 5`, as value lists. -/
def f12perms : List (List ℕ) :=
  [[0, 1, 2, 3, 4], [0, 1, 2, 4, 3], [0, 1, 3, 2, 4], [0, 1, 3, 4, 2], [0, 1, 4, 2, 3], [0, 1, 4, 3, 2],
   [0, 2, 1, 3, 4], [0, 2, 1, 4, 3], [0, 2, 3, 1, 4], [0, 2, 3, 4, 1], [0, 2, 4, 1, 3], [0, 2, 4, 3, 1],
   [0, 3, 1, 2, 4], [0, 3, 1, 4, 2], [0, 3, 2, 1, 4], [0, 3, 2, 4, 1], [0, 3, 4, 1, 2], [0, 3, 4, 2, 1],
   [0, 4, 1, 2, 3], [0, 4, 1, 3, 2], [0, 4, 2, 1, 3], [0, 4, 2, 3, 1], [0, 4, 3, 1, 2], [0, 4, 3, 2, 1],
   [1, 0, 2, 3, 4], [1, 0, 2, 4, 3], [1, 0, 3, 2, 4], [1, 0, 3, 4, 2], [1, 0, 4, 2, 3], [1, 0, 4, 3, 2],
   [1, 2, 0, 3, 4], [1, 2, 0, 4, 3], [1, 2, 3, 0, 4], [1, 2, 3, 4, 0], [1, 2, 4, 0, 3], [1, 2, 4, 3, 0],
   [1, 3, 0, 2, 4], [1, 3, 0, 4, 2], [1, 3, 2, 0, 4], [1, 3, 2, 4, 0], [1, 3, 4, 0, 2], [1, 3, 4, 2, 0],
   [1, 4, 0, 2, 3], [1, 4, 0, 3, 2], [1, 4, 2, 0, 3], [1, 4, 2, 3, 0], [1, 4, 3, 0, 2], [1, 4, 3, 2, 0],
   [2, 0, 1, 3, 4], [2, 0, 1, 4, 3], [2, 0, 3, 1, 4], [2, 0, 3, 4, 1], [2, 0, 4, 1, 3], [2, 0, 4, 3, 1],
   [2, 1, 0, 3, 4], [2, 1, 0, 4, 3], [2, 1, 3, 0, 4], [2, 1, 3, 4, 0], [2, 1, 4, 0, 3], [2, 1, 4, 3, 0],
   [2, 3, 0, 1, 4], [2, 3, 0, 4, 1], [2, 3, 1, 0, 4], [2, 3, 1, 4, 0], [2, 3, 4, 0, 1], [2, 3, 4, 1, 0],
   [2, 4, 0, 1, 3], [2, 4, 0, 3, 1], [2, 4, 1, 0, 3], [2, 4, 1, 3, 0], [2, 4, 3, 0, 1], [2, 4, 3, 1, 0],
   [3, 0, 1, 2, 4], [3, 0, 1, 4, 2], [3, 0, 2, 1, 4], [3, 0, 2, 4, 1], [3, 0, 4, 1, 2], [3, 0, 4, 2, 1],
   [3, 1, 0, 2, 4], [3, 1, 0, 4, 2], [3, 1, 2, 0, 4], [3, 1, 2, 4, 0], [3, 1, 4, 0, 2], [3, 1, 4, 2, 0],
   [3, 2, 0, 1, 4], [3, 2, 0, 4, 1], [3, 2, 1, 0, 4], [3, 2, 1, 4, 0], [3, 2, 4, 0, 1], [3, 2, 4, 1, 0],
   [3, 4, 0, 1, 2], [3, 4, 0, 2, 1], [3, 4, 1, 0, 2], [3, 4, 1, 2, 0], [3, 4, 2, 0, 1], [3, 4, 2, 1, 0],
   [4, 0, 1, 2, 3], [4, 0, 1, 3, 2], [4, 0, 2, 1, 3], [4, 0, 2, 3, 1], [4, 0, 3, 1, 2], [4, 0, 3, 2, 1],
   [4, 1, 0, 2, 3], [4, 1, 0, 3, 2], [4, 1, 2, 0, 3], [4, 1, 2, 3, 0], [4, 1, 3, 0, 2], [4, 1, 3, 2, 0],
   [4, 2, 0, 1, 3], [4, 2, 0, 3, 1], [4, 2, 1, 0, 3], [4, 2, 1, 3, 0], [4, 2, 3, 0, 1], [4, 2, 3, 1, 0],
   [4, 3, 0, 1, 2], [4, 3, 0, 2, 1], [4, 3, 1, 0, 2], [4, 3, 1, 2, 0], [4, 3, 2, 0, 1], [4, 3, 2, 1, 0]]

/-- The exported mixed-kernel witness: 26 squares and two vanishing minors. -/
def f12cert : List F12Entry :=
  [F12Entry.sc (448865285177661932907391259500207 / 384106109012744378611313065425568 : ℚ) [(-1, [1]), (-2, [1, 1]), (4, [5, 6]), (1, [0]), (2, [0, 0]), (-4, [7, 9])],
   F12Entry.sc (71166160648765095368670926915382291 / 12291395488407820115562018093618176 : ℚ) [(-1, [1]), (-2, [1, 1]), (4, [5, 6]), (1, [0]), (2, [0, 0]), (-4, [7, 8])],
   F12Entry.sc (18362256419203617095896895979324991 / 36874186465223460346686054280854528 : ℚ) [(-5, [1]), (2, [2]), (2, [4]), (-5, [5]), (6, [2, 4]), (-6, [1, 1]), (-6, [5, 5])],
   F12Entry.cr (3678999796946846728380340930113949 / 1493404551841550144040785198374608384 : ℚ) [(1, -18, [1]), (4, -18, [1]), (7, 18, [1]), (8, 18, [1])],
   F12Entry.cr (47356556847252368756026284038628395 / 12291395488407820115562018093618176 : ℚ) [(0, 2, [0]), (0, 1, [1]), (0, 1, [2]), (1, 1, [0]), (1, 2, [1]), (1, 1, [2]), (2, 1, [0]), (2, 1, [1]), (2, 2, [2]), (3, -1, [])],
   F12Entry.cr (6510613752128020510857191355900525 / 6145697744203910057781009046809088 : ℚ) [(2, -1, []), (2, -1, [0]), (2, -3, [1]), (2, -2, [4]), (2, 2, [9]), (0, -1, [1]), (0, 1, [2]), (0, 2, [5]), (1, 1, [0]), (1, -2, [1]), (1, 1, [2]), (1, 2, [5]), (2, 2, [5]), (3, 2, [8])],
   F12Entry.cr (13862418562588575728738992746461005 / 9218546616305865086671513570213632 : ℚ) [(0, 1, [0]), (0, 1, [1]), (0, 1, [2]), (0, 1, [3]), (4, 1, []), (5, 1, []), (6, 1, [])],
   F12Entry.cr (3393954547547821853084923072749021 / 1536424436050977514445252261702272 : ℚ) [(0, 1, []), (1, 1, []), (2, 1, []), (3, 1, []), (0, -1, [0]), (1, -1, [0]), (2, -1, [0]), (3, -1, [0])],
   F12Entry.sc (995073904476245196320833677849299 / 768212218025488757222626130851136 : ℚ) [(-3, []), (5, [0]), (-2, [1]), (-2, [2]), (-2, [4]), (-2, [5]), (6, [0, 0]), (8, [0, 1]), (8, [0, 2]), (4, [7, 7]), (4, [8, 9])],
   F12Entry.cr (562177048731903243765968967099081 / 768212218025488757222626130851136 : ℚ) [(0, 1, [1]), (0, 1, [2]), (0, 3, [5]), (1, -1, [0]), (1, -1, [2]), (1, 2, [5]), (2, -1, [0]), (2, -1, [1]), (2, 1, [5]), (3, 2, [8]), (0, 1, []), (0, 2, [0]), (0, 2, [4]), (1, -2, []), (2, -2, []), (2, -2, [4]), (8, -3, [5])],
   F12Entry.sc (599496339381639543308075248961963 / 6145697744203910057781009046809088 : ℚ) [(-3, []), (-9, [0]), (6, [1]), (-2, [2]), (-2, [4]), (-4, [5]), (-6, [0, 0]), (-12, [0, 2]), (8, [1, 1]), (12, [2, 7]), (-4, [5, 9])],
   F12Entry.sc (829358749519041503013467969309261 / 9218546616305865086671513570213632 : ℚ) [(3, []), (-3, [0]), (9, [1]), (6, [2]), (-6, [0, 0]), (6, [2, 6]), (6, [1, 1]), (-6, [3, 7])],
   F12Entry.sc (14349267406542657193661080816140623 / 36874186465223460346686054280854528 : ℚ) [(-3, []), (-9, [0]), (-4, [1]), (-2, [2]), (-2, [4]), (5, [5]), (-6, [0, 0]), (-12, [0, 1]), (12, [4, 7]), (6, [5, 5])],
   F12Entry.cr (117630813457159556198491371425074807 / 61456977442039100577810090468090880 : ℚ) [(0, 2, []), (1, 1, []), (2, 1, []), (3, 1, []), (4, -1, []), (5, -1, []), (6, -1, [])],
   F12Entry.cr (4398135863108935850673063187706961 / 12291395488407820115562018093618176 : ℚ) [(0, 2, []), (1, 2, []), (2, 2, []), (3, 1, []), (0, 1, [1]), (0, 1, [2]), (1, 1, [0]), (1, 1, [2]), (2, 1, [0]), (2, 1, [1]), (3, -2, [3])],
   F12Entry.cr (388064337626930511080736762736011 / 3072848872101955028890504523404544 : ℚ) [(0, 3, []), (0, 1, [0]), (0, 3, [4]), (0, 3, [5]), (0, 1, [6]), (0, 1, [1]), (0, 1, [2]), (1, 2, []), (1, 1, [0]), (1, 1, [2]), (1, 2, [4]), (1, 2, [5]), (2, 2, []), (2, 1, [0]), (2, 1, [1]), (2, 2, [4]), (2, 2, [5]), (3, -2, [7])],
   F12Entry.cr (2284831314034028249167066132058137 / 9218546616305865086671513570213632 : ℚ) [(0, 4, []), (0, 8, [0]), (0, 1, [1]), (0, 6, [4]), (0, 6, [5]), (1, -2, []), (1, 1, [0]), (1, 2, [4]), (1, -2, [5]), (2, -2, []), (2, 1, [0]), (2, -2, [4]), (2, 2, [5]), (4, 6, [7]), (0, 1, [2]), (1, -3, [2]), (2, -3, [1]), (5, 6, [7])],
   F12Entry.sc (6129438966940721468365616139201915 / 12291395488407820115562018093618176 : ℚ) [(6, []), (3, [0]), (9, [1]), (4, [2]), (4, [4]), (9, [5]), (-2, [0, 0]), (4, [0, 1]), (4, [0, 2]), (6, [1, 1]), (6, [5, 5]), (-4, [7, 7])],
   F12Entry.cr (24919766566970530890428738059629 / 3072848872101955028890504523404544 : ℚ) [(0, 4, []), (0, -4, [0]), (0, 3, [1]), (0, 5, [2]), (1, 4, []), (1, 1, [0]), (1, 5, [2]), (1, -2, [4]), (1, 5, [5]), (2, 4, []), (2, 1, [0]), (2, 3, [1]), (2, 4, [4]), (2, -1, [5]), (6, 6, [7]), (0, -2, [4]), (0, -1, [5]), (1, -2, [1]), (4, 3, [5]), (7, -3, [5])],
   F12Entry.cr (306974824934353858053508522752505 / 768212218025488757222626130851136 : ℚ) [(0, 5, []), (0, -2, [0]), (0, 6, [1]), (0, 4, [2]), (1, 5, []), (1, 2, [0]), (1, 4, [2]), (1, -1, [4]), (1, 4, [5]), (2, 5, []), (2, 2, [0]), (2, 6, [1]), (2, 2, [4]), (2, -2, [5]), (6, 6, [7]), (0, -1, [4]), (0, -2, [5]), (1, 2, [1]), (9, 3, [4])],
   F12Entry.cr (529042798043215149061425679344499 / 36874186465223460346686054280854528 : ℚ) [(0, 1, []), (0, 2, [0]), (0, -6, [1]), (0, 8, [2]), (0, -8, [4]), (0, 2, [5]), (1, 4, []), (1, 10, [0]), (1, -4, [1]), (1, 10, [2]), (1, -6, [4]), (1, 6, [5]), (2, 7, []), (2, 4, [0]), (2, -6, [1]), (2, -2, [4]), (2, 8, [5]), (4, 6, []), (4, 12, [0]), (4, 6, [1]), (4, 6, [2]), (4, 12, [5]), (5, 6, [0]), (5, -6, [1]), (9, 12, [6]), (5, 9, []), (7, 9, []), (9, 18, [9])],
   F12Entry.cr (8121284067800281108974462313729 / 55311279697835190520029081421281792 : ℚ) [(0, -1, []), (0, -2, [0]), (0, -8, [1]), (0, 4, [4]), (0, -10, [5]), (1, 8, []), (1, 2, [0]), (1, -6, [1]), (1, -6, [2]), (1, 10, [4]), (1, 2, [5]), (2, 5, []), (2, -4, [0]), (2, 14, [4]), (2, -8, [5]), (4, -6, []), (4, -12, [0]), (4, -6, [1]), (4, -6, [2]), (4, -12, [5]), (5, -18, [0]), (8, 18, [1]), (0, -12, [2]), (5, -9, []), (7, -9, []), (9, -18, [9])],
   F12Entry.cr (8310920413790014110549407018173 / 27655639848917595260014540710640896 : ℚ) [(0, -1, []), (0, -2, [0]), (0, 10, [1]), (0, -14, [4]), (0, -10, [5]), (1, 8, []), (1, -52, [0]), (1, 6, [2]), (1, -14, [4]), (1, 8, [5]), (2, 14, []), (2, -40, [0]), (2, 14, [4]), (2, -8, [5]), (4, 12, []), (4, -48, [0]), (4, -6, [1]), (4, 12, [2]), (4, 6, [5]), (5, -36, [0]), (7, 9, []), (8, 18, [9]), (0, 6, [2]), (5, 18, []), (5, 18, [1]), (9, 36, [8])],
   F12Entry.cr (2586357511598616615824001796735135 / 165933839093505571560087244263845376 : ℚ) [(0, 6, [1]), (0, -6, [4]), (0, -12, [5]), (1, 18, []), (1, 18, [2]), (1, 18, [5]), (2, 9, []), (2, -18, [0]), (4, 18, []), (4, 18, [2]), (4, 18, [5]), (5, -18, [0]), (8, 18, [9]), (0, 12, [2]), (5, 9, []), (9, 18, [9])],
   F12Entry.cr (383232879778412734992909149327413 / 73748372930446920693372108561709056 : ℚ) [(0, -14, [1]), (0, 2, [2]), (0, 32, [4]), (0, 4, [5]), (1, -6, []), (1, 18, [0]), (1, -4, [1]), (1, -2, [2]), (1, 28, [4]), (1, -4, [5]), (2, 12, []), (2, -18, [0]), (2, -6, [1]), (2, 12, [4]), (4, 24, [0]), (4, 12, [1]), (5, -12, [0]), (5, 12, [1]), (9, 12, [5]), (5, 18, []), (7, 18, []), (9, 36, [7])],
   F12Entry.cr (599496339381639543308075248961963 / 442490237582681524160232651370254336 : ℚ) [(0, 6, []), (0, 12, [0]), (0, -12, [1]), (0, -12, [2]), (0, 36, [4]), (0, 36, [5]), (1, 24, []), (1, 24, [0]), (1, 48, [4]), (1, 24, [5]), (2, 24, []), (2, 24, [0]), (2, 24, [4]), (2, 48, [5]), (8, 36, [7]), (9, 36, [7])],
   F12Entry.mi (7011241692814334475967837522634657 / 192053054506372189305656532712784 : ℚ) [0, 1, 2, 3] [0, 1, 2, 3] (-1),
   F12Entry.mi (10706496399061108979092048928671387 / 192053054506372189305656532712784 : ℚ) [0, 1, 2, 3] [0, 1, 2, 4] (1)]

/-- A trie over sorted monomials: each node stores an orbit index and the index in `f12perms`
of a permutation that moves the monomial onto the representative of that orbit. -/
inductive F12Trie
  | leaf
  | node (k w : ℕ) (kids : List F12Trie)

/-- Look up a sorted monomial; the children of a node are indexed from the previous edge `last`. -/
def F12Trie.find : F12Trie → ℕ → List ℕ → Option (ℕ × ℕ)
  | .leaf, _, _ => none
  | .node k w _, _, [] => some (k, w)
  | .node _ _ kids, last, a :: s => F12Trie.find (kids.getD (a - last) .leaf) a s

/-- Orbit indices and witnesses for the 1001 sorted monomials of degree at most four. -/
def f12trie : F12Trie :=
  .node 0 0 [
    .node 1 0 [
      .node 2 0 [.node 5 0 [.node 12 0 [], .node 13 0 [], .node 13 2 [], .node 13 3 [], .node 13 24 [], .node 13 26 [], .node 13 27 [], .node 14 0 [], .node 14 1 [], .node 14 4 []], .node 6 0 [.node 15 0 [], .node 16 0 [], .node 16 1 [], .node 17 0 [], .node 18 0 [], .node 18 1 [], .node 19 0 [], .node 19 1 [], .node 20 0 []], .node 6 2 [.node 15 2 [], .node 16 4 [], .node 18 2 [], .node 17 2 [], .node 18 4 [], .node 19 2 [], .node 20 2 [], .node 19 4 []], .node 6 3 [.node 15 3 [], .node 18 3 [], .node 18 5 [], .node 17 3 [], .node 20 3 [], .node 19 3 [], .node 19 5 []], .node 6 24 [.node 15 24 [], .node 16 24 [], .node 16 25 [], .node 19 24 [], .node 19 25 [], .node 20 24 []], .node 6 26 [.node 15 26 [], .node 16 28 [], .node 19 26 [], .node 20 26 [], .node 19 28 []], .node 6 27 [.node 15 27 [], .node 20 27 [], .node 19 27 [], .node 19 29 []], .node 7 0 [.node 21 0 [], .node 22 0 [], .node 22 2 []], .node 7 1 [.node 21 1 [], .node 22 3 []], .node 7 4 [.node 21 4 []]],
      .node 3 0 [.node 6 6 [.node 13 6 [], .node 16 6 [], .node 16 7 [], .node 17 6 [], .node 19 6 [], .node 19 7 [], .node 18 6 [], .node 18 7 [], .node 20 6 []], .node 8 0 [.node 16 8 [], .node 23 0 [], .node 24 0 [], .node 24 2 [], .node 25 0 [], .node 24 12 [], .node 25 6 [], .node 25 8 []], .node 8 1 [.node 16 9 [], .node 24 1 [], .node 25 1 [], .node 24 3 [], .node 25 7 [], .node 24 13 [], .node 25 9 []], .node 9 0 [.node 17 48 [], .node 24 24 [], .node 24 25 [], .node 24 30 [], .node 24 31 [], .node 26 0 []], .node 10 0 [.node 19 50 [], .node 25 28 [], .node 27 0 [], .node 28 0 [], .node 28 26 []], .node 10 1 [.node 19 51 [], .node 28 1 [], .node 27 1 [], .node 28 27 []], .node 10 6 [.node 19 60 [], .node 25 42 [], .node 28 36 []], .node 10 7 [.node 19 61 [], .node 28 37 []], .node 11 0 [.node 22 64 []]],
      .node 3 2 [.node 6 8 [.node 13 8 [], .node 16 10 [], .node 19 8 [], .node 17 8 [], .node 19 10 [], .node 18 8 [], .node 20 8 [], .node 18 10 []], .node 8 4 [.node 16 11 [], .node 25 4 [], .node 24 4 [], .node 24 5 [], .node 25 10 [], .node 25 11 [], .node 24 16 []], .node 10 2 [.node 19 48 [], .node 24 26 [], .node 25 25 [], .node 27 2 [], .node 28 24 [], .node 28 2 []], .node 9 2 [.node 17 50 [], .node 24 28 [], .node 24 32 [], .node 26 2 [], .node 24 34 []], .node 10 4 [.node 19 53 [], .node 28 4 [], .node 28 29 [], .node 27 4 []], .node 10 8 [.node 19 62 [], .node 28 38 [], .node 25 44 []], .node 11 2 [.node 22 61 [], .node 28 40 []], .node 10 10 [.node 19 64 []]],
      .node 3 3 [.node 6 9 [.node 13 9 [], .node 19 9 [], .node 19 11 [], .node 17 9 [], .node 20 9 [], .node 18 9 [], .node 18 11 []], .node 10 3 [.node 19 49 [], .node 25 24 [], .node 24 27 [], .node 28 25 [], .node 27 3 [], .node 28 3 []], .node 10 5 [.node 19 52 [], .node 24 29 [], .node 28 28 [], .node 28 5 [], .node 27 5 []], .node 9 3 [.node 17 51 [], .node 26 3 [], .node 24 33 [], .node 24 35 []], .node 11 3 [.node 22 60 [], .node 28 39 [], .node 28 41 []], .node 10 9 [.node 19 63 [], .node 25 45 []], .node 10 11 [.node 19 65 []]],
      .node 3 24 [.node 6 48 [.node 13 48 [], .node 16 48 [], .node 16 49 [], .node 18 48 [], .node 18 49 [], .node 20 48 []], .node 8 24 [.node 16 50 [], .node 23 24 [], .node 24 72 [], .node 25 48 [], .node 25 50 []], .node 8 25 [.node 16 51 [], .node 25 49 [], .node 24 73 [], .node 25 51 []], .node 10 48 [.node 19 84 [], .node 25 102 [], .node 28 78 []], .node 10 49 [.node 19 85 [], .node 28 79 []], .node 11 24 [.node 22 88 []]],
      .node 3 26 [.node 6 50 [.node 13 50 [], .node 16 52 [], .node 18 50 [], .node 20 50 [], .node 18 52 []], .node 8 28 [.node 16 53 [], .node 25 52 [], .node 25 53 [], .node 24 76 []], .node 10 50 [.node 19 86 [], .node 28 80 [], .node 25 104 []], .node 11 26 [.node 22 85 [], .node 28 82 []], .node 10 52 [.node 19 88 []]],
      .node 3 27 [.node 6 51 [.node 13 51 [], .node 20 51 [], .node 18 51 [], .node 18 53 []], .node 11 27 [.node 22 84 [], .node 28 81 [], .node 28 83 []], .node 10 51 [.node 19 87 [], .node 25 105 []], .node 10 53 [.node 19 89 []]],
      .node 4 0 [.node 7 60 [.node 14 60 [], .node 20 90 [], .node 20 92 []], .node 11 90 [.node 20 91 [], .node 26 90 []], .node 11 92 [.node 20 94 []]],
      .node 4 1 [.node 7 61 [.node 14 61 [], .node 20 93 []], .node 11 93 [.node 20 95 []]],
      .node 4 4 [.node 7 64 [.node 14 64 []]]],
    .node 1 6 [
      .node 2 6 [.node 5 6 [.node 12 6 [], .node 13 12 [], .node 13 13 [], .node 13 30 [], .node 14 6 [], .node 14 7 [], .node 13 36 [], .node 13 37 [], .node 14 18 []], .node 6 12 [.node 15 12 [], .node 16 18 [], .node 18 12 [], .node 19 12 [], .node 20 12 [], .node 17 12 [], .node 18 18 [], .node 19 18 []], .node 6 13 [.node 15 13 [], .node 18 13 [], .node 20 13 [], .node 19 13 [], .node 18 19 [], .node 17 13 [], .node 19 19 []], .node 6 30 [.node 15 30 [], .node 19 30 [], .node 19 31 [], .node 16 30 [], .node 16 31 [], .node 20 30 []], .node 7 6 [.node 21 6 [], .node 22 6 [], .node 19 36 [], .node 20 37 [], .node 22 12 []], .node 7 7 [.node 21 7 [], .node 20 36 [], .node 19 37 [], .node 22 13 []], .node 6 36 [.node 15 36 [], .node 16 42 [], .node 19 42 []], .node 6 37 [.node 15 37 [], .node 19 43 []], .node 7 18 [.node 21 18 []]],
      .node 3 12 [.node 6 14 [.node 13 14 [], .node 16 20 [], .node 19 14 [], .node 18 14 [], .node 20 14 [], .node 17 14 [], .node 19 20 [], .node 18 20 []], .node 8 18 [.node 16 21 [], .node 25 18 [], .node 25 20 [], .node 25 21 [], .node 24 18 [], .node 24 19 [], .node 24 22 []], .node 10 12 [.node 19 54 [], .node 27 12 [], .node 28 30 [], .node 24 36 [], .node 25 31 [], .node 28 12 []], .node 10 14 [.node 19 56 [], .node 28 32 [], .node 24 38 [], .node 28 14 [], .node 25 34 []], .node 11 12 [.node 22 51 [], .node 26 12 [], .node 28 43 [], .node 28 46 []], .node 9 12 [.node 17 60 [], .node 24 42 [], .node 24 44 []], .node 10 18 [.node 19 67 [], .node 27 18 []], .node 10 20 [.node 19 70 []]],
      .node 3 13 [.node 6 15 [.node 13 15 [], .node 19 15 [], .node 20 15 [], .node 18 15 [], .node 19 21 [], .node 17 15 [], .node 18 21 []], .node 10 13 [.node 19 55 [], .node 28 31 [], .node 27 13 [], .node 25 30 [], .node 24 37 [], .node 28 13 []], .node 11 13 [.node 22 50 [], .node 28 33 [], .node 28 42 [], .node 26 13 [], .node 28 47 []], .node 10 15 [.node 19 57 [], .node 28 15 [], .node 24 39 [], .node 25 35 []], .node 10 19 [.node 19 66 [], .node 24 43 [], .node 27 19 []], .node 9 13 [.node 17 61 [], .node 24 45 []], .node 10 21 [.node 19 71 []]],
      .node 3 30 [.node 6 54 [.node 13 54 [], .node 18 54 [], .node 18 55 [], .node 16 54 [], .node 16 55 [], .node 20 54 []], .node 10 54 [.node 19 74 [], .node 25 96 [], .node 24 78 [], .node 25 55 [], .node 28 72 []], .node 10 55 [.node 19 75 [], .node 25 54 [], .node 24 79 [], .node 28 73 []], .node 8 30 [.node 16 60 [], .node 23 30 [], .node 25 60 []], .node 8 31 [.node 16 61 [], .node 25 61 []], .node 11 30 [.node 22 94 []]],
      .node 4 6 [.node 7 50 [.node 14 50 [], .node 20 76 [], .node 19 80 [], .node 22 74 [], .node 20 82 []], .node 11 76 [.node 20 77 [], .node 28 86 [], .node 28 87 [], .node 26 76 []], .node 10 60 [.node 18 60 [], .node 25 66 [], .node 25 110 []], .node 11 37 [.node 20 61 [], .node 28 93 []], .node 11 82 [.node 20 88 []]],
      .node 4 7 [.node 7 51 [.node 14 51 [], .node 22 75 [], .node 19 81 [], .node 20 83 []], .node 11 36 [.node 20 60 [], .node 25 67 [], .node 28 92 []], .node 10 61 [.node 18 61 [], .node 25 111 []], .node 11 83 [.node 20 89 []]],
      .node 3 36 [.node 6 60 [.node 13 60 [], .node 16 66 [], .node 18 66 []], .node 8 42 [.node 16 67 [], .node 24 90 []], .node 10 66 [.node 19 94 []]],
      .node 3 37 [.node 6 61 [.node 13 61 [], .node 18 67 []], .node 10 67 [.node 19 95 []]],
      .node 4 18 [.node 7 70 [.node 14 70 []]]],
    .node 1 8 [
      .node 2 8 [.node 5 8 [.node 12 8 [], .node 13 16 [], .node 14 8 [], .node 13 32 [], .node 14 10 [], .node 13 38 [], .node 14 20 [], .node 13 40 []], .node 6 16 [.node 15 16 [], .node 20 16 [], .node 18 16 [], .node 19 16 [], .node 18 22 [], .node 19 22 [], .node 17 16 []], .node 7 8 [.node 21 8 [], .node 19 32 [], .node 22 8 [], .node 19 38 [], .node 22 14 [], .node 20 40 []], .node 6 32 [.node 15 32 [], .node 19 34 [], .node 16 32 [], .node 20 32 [], .node 16 34 []], .node 7 10 [.node 21 10 [], .node 20 38 [], .node 22 16 [], .node 19 40 []], .node 6 38 [.node 15 38 [], .node 19 44 [], .node 16 44 []], .node 7 20 [.node 21 20 [], .node 19 46 []], .node 6 40 [.node 15 40 []]],
      .node 3 16 [.node 6 17 [.node 13 17 [], .node 20 17 [], .node 19 17 [], .node 18 17 [], .node 19 23 [], .node 18 23 [], .node 17 17 []], .node 11 16 [.node 22 48 [], .node 28 34 [], .node 28 35 [], .node 28 44 [], .node 28 45 [], .node 26 16 []], .node 10 16 [.node 19 58 [], .node 27 16 [], .node 25 32 [], .node 28 16 [], .node 24 40 []], .node 10 17 [.node 19 59 [], .node 28 17 [], .node 25 33 [], .node 24 41 []], .node 10 22 [.node 19 68 [], .node 27 22 [], .node 24 46 []], .node 10 23 [.node 19 69 [], .node 24 47 []], .node 9 16 [.node 17 64 []]],
      .node 4 8 [.node 7 48 [.node 14 48 [], .node 19 72 [], .node 20 73 [], .node 19 78 [], .node 20 79 [], .node 22 72 []], .node 10 56 [.node 18 56 [], .node 25 98 [], .node 24 80 [], .node 28 74 [], .node 25 58 []], .node 11 73 [.node 20 75 [], .node 28 84 [], .node 26 73 [], .node 28 89 []], .node 10 62 [.node 18 62 [], .node 25 108 [], .node 25 68 []], .node 11 79 [.node 20 85 [], .node 28 95 []], .node 11 40 [.node 20 64 []]],
      .node 3 32 [.node 6 56 [.node 13 56 [], .node 18 58 [], .node 16 56 [], .node 20 56 [], .node 16 58 []], .node 10 58 [.node 19 77 [], .node 25 56 [], .node 28 76 [], .node 24 82 []], .node 8 32 [.node 16 62 [], .node 25 62 [], .node 23 32 []], .node 11 32 [.node 22 91 [], .node 25 64 []], .node 8 34 [.node 16 64 []]],
      .node 4 10 [.node 7 53 [.node 14 53 [], .node 22 77 [], .node 20 81 [], .node 19 83 []], .node 11 38 [.node 20 62 [], .node 28 90 [], .node 25 70 []], .node 11 81 [.node 20 87 [], .node 25 113 []], .node 10 64 [.node 18 64 []]],
      .node 3 38 [.node 6 62 [.node 13 62 [], .node 18 68 [], .node 16 68 []], .node 10 68 [.node 19 91 [], .node 24 92 []], .node 8 44 [.node 16 70 []]],
      .node 4 20 [.node 7 67 [.node 14 67 [], .node 19 93 []], .node 10 70 [.node 18 70 []]],
      .node 3 40 [.node 6 64 [.node 13 64 []]]],
    .node 1 9 [
      .node 2 9 [.node 5 9 [.node 12 9 [], .node 14 9 [], .node 14 11 [], .node 13 33 [], .node 14 21 [], .node 13 39 [], .node 13 41 []], .node 7 9 [.node 21 9 [], .node 22 9 [], .node 19 33 [], .node 22 15 [], .node 19 39 [], .node 20 41 []], .node 7 11 [.node 21 11 [], .node 19 35 [], .node 22 17 [], .node 20 39 [], .node 19 41 []], .node 6 33 [.node 15 33 [], .node 20 33 [], .node 16 33 [], .node 16 35 []], .node 7 21 [.node 21 21 [], .node 19 45 [], .node 19 47 []], .node 6 39 [.node 15 39 [], .node 16 45 []], .node 6 41 [.node 15 41 []]],
      .node 4 9 [.node 7 49 [.node 14 49 [], .node 20 72 [], .node 19 73 [], .node 20 78 [], .node 19 79 [], .node 22 73 []], .node 11 72 [.node 20 74 [], .node 25 99 [], .node 26 72 [], .node 28 85 [], .node 28 88 []], .node 10 57 [.node 18 57 [], .node 28 75 [], .node 24 81 [], .node 25 59 []], .node 11 78 [.node 20 84 [], .node 25 109 [], .node 28 94 []], .node 10 63 [.node 18 63 [], .node 25 69 []], .node 11 41 [.node 20 65 []]],
      .node 4 11 [.node 7 52 [.node 14 52 [], .node 19 76 [], .node 20 80 [], .node 22 76 [], .node 19 82 []], .node 10 59 [.node 18 59 [], .node 28 77 [], .node 25 57 [], .node 24 83 []], .node 11 80 [.node 20 86 [], .node 28 91 [], .node 25 112 []], .node 11 39 [.node 20 63 [], .node 25 71 []], .node 10 65 [.node 18 65 []]],
      .node 3 33 [.node 6 57 [.node 13 57 [], .node 20 57 [], .node 16 57 [], .node 16 59 []], .node 11 33 [.node 22 90 [], .node 25 63 [], .node 25 65 []], .node 8 33 [.node 16 63 [], .node 23 33 []], .node 8 35 [.node 16 65 []]],
      .node 4 21 [.node 7 66 [.node 14 66 [], .node 19 90 [], .node 19 92 []], .node 10 69 [.node 18 69 [], .node 24 93 []], .node 10 71 [.node 18 71 []]],
      .node 3 39 [.node 6 63 [.node 13 63 [], .node 16 69 []], .node 8 45 [.node 16 71 []]],
      .node 3 41 [.node 6 65 [.node 13 65 []]]],
    .node 1 48 [
      .node 2 48 [.node 5 48 [.node 12 48 [], .node 13 72 [], .node 13 73 [], .node 13 78 [], .node 13 79 [], .node 14 96 []], .node 6 72 [.node 15 72 [], .node 16 96 [], .node 17 72 [], .node 18 96 [], .node 19 96 []], .node 6 73 [.node 15 73 [], .node 18 97 [], .node 17 73 [], .node 19 97 []], .node 6 78 [.node 15 78 [], .node 16 102 [], .node 19 102 []], .node 6 79 [.node 15 79 [], .node 19 103 []], .node 7 96 [.node 21 96 []]],
      .node 3 72 [.node 6 74 [.node 13 74 [], .node 16 98 [], .node 17 74 [], .node 19 98 [], .node 18 98 []], .node 8 96 [.node 16 99 [], .node 24 96 [], .node 24 97 [], .node 24 100 []], .node 9 72 [.node 17 84 [], .node 24 102 [], .node 24 104 []], .node 10 96 [.node 19 109 [], .node 27 96 []], .node 10 98 [.node 19 112 []]],
      .node 3 73 [.node 6 75 [.node 13 75 [], .node 19 99 [], .node 17 75 [], .node 18 99 []], .node 10 97 [.node 19 108 [], .node 24 103 [], .node 27 97 []], .node 9 73 [.node 17 85 [], .node 24 105 []], .node 10 99 [.node 19 113 []]],
      .node 3 78 [.node 6 84 [.node 13 84 [], .node 16 108 [], .node 18 108 []], .node 8 102 [.node 16 109 [], .node 24 114 []], .node 10 108 [.node 19 118 []]],
      .node 3 79 [.node 6 85 [.node 13 85 [], .node 18 109 []], .node 10 109 [.node 19 119 []]],
      .node 4 96 [.node 7 112 [.node 14 112 []]]],
    .node 1 50 [
      .node 2 50 [.node 5 50 [.node 12 50 [], .node 13 76 [], .node 13 80 [], .node 14 98 [], .node 13 82 []], .node 6 76 [.node 15 76 [], .node 18 100 [], .node 19 100 [], .node 17 76 []], .node 6 80 [.node 15 80 [], .node 19 104 [], .node 16 104 []], .node 7 98 [.node 21 98 [], .node 19 106 []], .node 6 82 [.node 15 82 []]],
      .node 3 76 [.node 6 77 [.node 13 77 [], .node 19 101 [], .node 18 101 [], .node 17 77 []], .node 10 100 [.node 19 110 [], .node 27 100 [], .node 24 106 []], .node 10 101 [.node 19 111 [], .node 24 107 []], .node 9 76 [.node 17 88 []]],
      .node 3 80 [.node 6 86 [.node 13 86 [], .node 18 110 [], .node 16 110 []], .node 10 110 [.node 19 115 [], .node 24 116 []], .node 8 104 [.node 16 112 []]],
      .node 4 98 [.node 7 109 [.node 14 109 [], .node 19 117 []], .node 10 112 [.node 18 112 []]],
      .node 3 82 [.node 6 88 [.node 13 88 []]]],
    .node 1 51 [
      .node 2 51 [.node 5 51 [.node 12 51 [], .node 14 99 [], .node 13 81 [], .node 13 83 []], .node 7 99 [.node 21 99 [], .node 19 105 [], .node 19 107 []], .node 6 81 [.node 15 81 [], .node 16 105 []], .node 6 83 [.node 15 83 []]],
      .node 4 99 [.node 7 108 [.node 14 108 [], .node 19 114 [], .node 19 116 []], .node 10 111 [.node 18 111 [], .node 24 117 []], .node 10 113 [.node 18 113 []]],
      .node 3 81 [.node 6 87 [.node 13 87 [], .node 16 111 []], .node 8 105 [.node 16 113 []]],
      .node 3 83 [.node 6 89 [.node 13 89 []]]],
    .node 1 60 [
      .node 2 60 [.node 5 60 [.node 12 60 [], .node 13 90 [], .node 13 92 []], .node 6 90 [.node 15 90 [], .node 17 90 []], .node 6 92 [.node 15 92 []]],
      .node 3 90 [.node 6 91 [.node 13 91 [], .node 17 91 []], .node 9 90 [.node 17 94 []]],
      .node 3 92 [.node 6 94 [.node 13 94 []]]],
    .node 1 61 [
      .node 2 61 [.node 5 61 [.node 12 61 [], .node 13 93 []], .node 6 93 [.node 15 93 []]],
      .node 3 93 [.node 6 95 [.node 13 95 []]]],
    .node 1 64 [
      .node 2 64 [.node 5 64 [.node 12 64 []]]]]

def f12orbit (m : List ℕ) : Option ℕ :=
  match f12trie.find 0 (f12sort m) with
  | some (k, _) => if k < 29 then some k else none
  | none => none

def f12sortedFrom : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | k, d + 1 => (List.range' k (10 - k)).flatMap fun a => (f12sortedFrom a d).map (a :: ·)

def f12allMonos : List (List ℕ) := (List.range 5).flatMap fun d => f12sortedFrom 0 d

def f12isPerm (v : List ℕ) : Bool := v.length == 5 && v.all (· < 5) && decide v.Nodup

/-- Every sorted monomial of degree at most four is moved onto its orbit representative by the
stored witness permutation. -/
def f12tableOk : Bool :=
  f12perms.all f12isPerm &&
    f12allMonos.all fun s => match f12trie.find 0 (f12sort s) with
      | some (k, w) => decide (k < 29) && decide (w < 120) &&
          f12sort (s.map (f12eactV (f12perms.getD w []))) == f12reps.getD k []
      | none => false

/-! ### Orbit sums -/

def f12upd : List ℤ → ℕ → ℤ → List ℤ
  | [], _, _ => []
  | a :: l, 0, c => (a + c) :: l
  | a :: l, k + 1, c => a :: f12upd l k c

def f12step (acc : List ℤ) (p : ℤ × List ℕ) : List ℤ :=
  match f12orbit p.2 with
  | some k => f12upd acc k p.1
  | none => acc

def f12accum (P : F12Poly) : List ℤ := P.foldl f12step (List.replicate 29 0)

def f12valid (P : F12Poly) : Bool :=
  P.all fun p => decide (p.2.length ≤ 4) && p.2.all (· < 10) && (f12orbit p.2).isSome


def f12eps : ℚ := 1 / 256

/-- The whole certificate check: validity and the 29 orbit-sum identities. -/
def f12check : Bool :=
  f12valid f12rig && f12valid f12lhs && f12cert.all (fun E => f12valid E.poly) &&
    (List.range 29).all fun k =>
      f12eps * ((f12accum f12rig).getD k 0 : ℚ) +
          (f12cert.map fun E => E.weight * ((f12accum E.poly).getD k 0 : ℚ)).sum ==
        ((f12accum f12lhs).getD k 0 : ℚ)

set_option maxRecDepth 100000 in
theorem f12_tableOk : f12tableOk = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem f12_checkOk : f12check = true := by
  decide +kernel

/-! ### Semantics of the computable layer -/

noncomputable section

def f12mono (x : ℕ → ℝ) (m : List ℕ) : ℝ := (m.map x).prod

def f12eval (x : ℕ → ℝ) (P : F12Poly) : ℝ := (P.map fun p => (p.1 : ℝ) * f12mono x p.2).sum

theorem f12eval_cons (x : ℕ → ℝ) (p : ℤ × List ℕ) (P : F12Poly) :
    f12eval x (p :: P) = p.1 * f12mono x p.2 + f12eval x P := by
  simp [f12eval]

theorem f12eval_append (x : ℕ → ℝ) (P R : F12Poly) :
    f12eval x (P ++ R) = f12eval x P + f12eval x R := by
  simp [f12eval]

theorem f12eval_mapmul (x : ℕ → ℝ) (a : ℤ) (m : List ℕ) (R : F12Poly) :
    f12eval x (R.map fun q => (a * q.1, m ++ q.2)) = a * f12mono x m * f12eval x R := by
  induction R with
  | nil => simp [f12eval]
  | cons q R ih =>
    rw [List.map_cons, f12eval_cons, ih, f12eval_cons]
    simp only [f12mono, List.map_append, List.prod_append]
    push_cast
    ring

theorem f12eval_pmul (x : ℕ → ℝ) (P R : F12Poly) :
    f12eval x (f12pmul P R) = f12eval x P * f12eval x R := by
  induction P with
  | nil => simp [f12pmul, f12eval]
  | cons p P ih =>
    simp only [f12pmul, List.flatMap_cons, f12eval_append] at ih ⊢
    rw [f12eval_mapmul, ih, f12eval_cons]
    ring

theorem f12eval_neg (x : ℕ → ℝ) (P : F12Poly) : f12eval x (f12neg P) = -f12eval x P := by
  induction P with
  | nil => simp [f12neg, f12eval]
  | cons p P ih =>
    simp only [f12neg, List.map_cons] at ih ⊢
    rw [f12eval_cons, f12eval_cons, ih]
    push_cast
    ring

theorem f12eval_smul (x : ℕ → ℝ) (c : ℤ) (P : F12Poly) :
    f12eval x (f12smul c P) = c * f12eval x P := by
  induction P with
  | nil => simp [f12smul, f12eval]
  | cons p P ih =>
    simp only [f12smul, List.map_cons] at ih ⊢
    rw [f12eval_cons, f12eval_cons, ih]
    push_cast
    ring

theorem f12eval_flatMap {α : Type} (x : ℕ → ℝ) (l : List α) (F : α → F12Poly) :
    f12eval x (l.flatMap F) = (l.map fun a => f12eval x (F a)).sum := by
  induction l with
  | nil => simp [f12eval]
  | cons a l ih => rw [List.flatMap_cons, f12eval_append, ih, List.map_cons, List.sum_cons]

theorem f12eval_congr {x y : ℕ → ℝ} {P : F12Poly} (h : ∀ p ∈ P, ∀ e ∈ p.2, x e = y e) :
    f12eval x P = f12eval y P := by
  unfold f12eval
  congr 1
  refine List.map_congr_left fun p hp => ?_
  unfold f12mono
  rw [List.map_congr_left (h p hp)]

theorem f12_list_range_sum (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-! ### Edge tables -/

def f12fin (n : ℕ) : Fin 5 := ⟨n % 5, Nat.mod_lt _ (by norm_num)⟩

theorem f12fin_val (i : Fin 5) : f12fin (i : ℕ) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem f12fin_val' {n : ℕ} (h : n < 5) : (f12fin n : ℕ) = n := Nat.mod_eq_of_lt h

theorem f12_tab : ∀ i < 5, ∀ j < 5, i ≠ j → f12eIdx i j < 10 ∧
    ((f12eA (f12eIdx i j) = i ∧ f12eB (f12eIdx i j) = j) ∨
      (f12eA (f12eIdx i j) = j ∧ f12eB (f12eIdx i j) = i)) := by
  decide

theorem f12_edge : ∀ e < 10, f12eA e < 5 ∧ f12eB e < 5 ∧ f12eA e ≠ f12eB e ∧
    f12eIdx (f12eA e) (f12eB e) = e := by
  decide

theorem f12_symm : ∀ i < 5, ∀ j < 5, f12eIdx i j = f12eIdx j i := by
  decide

/-- The ten edge variables of a Gram matrix. -/
def f12x (g : GramEntries) (e : ℕ) : ℝ := g (f12fin (f12eA e)) (f12fin (f12eB e))

theorem f12_gP {g : GramEntries} (hg : UnitDiagonalSymmetric g) (i j : Fin 5) :
    g i j = f12eval (f12x g) (f12gP i j) := by
  by_cases h : (i : ℕ) = j
  · have : i = j := Fin.ext h
    subst this
    simp [f12gP, f12eval, f12mono, hg.1]
  · obtain ⟨-, hk⟩ := f12_tab i i.isLt j j.isLt h
    simp only [f12gP, h, ite_false, f12eval, f12mono, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.prod_cons, List.prod_nil]
    unfold f12x
    rcases hk with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb, f12fin_val, f12fin_val]
      push_cast
      ring
    · rw [ha, hb, f12fin_val, f12fin_val, hg.2 j i]
      push_cast
      ring

/-! ### The action of `S₅` on edges -/

def f12eact (σ : Equiv.Perm (Fin 5)) (e : ℕ) : ℕ :=
  f12eIdx (σ (f12fin (f12eA e))) (σ (f12fin (f12eB e)))

theorem f12_ne_of_edge (σ : Equiv.Perm (Fin 5)) {e : ℕ} (he : e < 10) :
    (σ (f12fin (f12eA e)) : ℕ) ≠ σ (f12fin (f12eB e)) := by
  obtain ⟨ha, hb, hab, -⟩ := f12_edge e he
  intro h
  have h2 := congrArg Fin.val (σ.injective (Fin.ext h))
  rw [f12fin_val' ha, f12fin_val' hb] at h2
  exact hab h2

theorem f12eact_lt (σ : Equiv.Perm (Fin 5)) {e : ℕ} (he : e < 10) : f12eact σ e < 10 :=
  (f12_tab _ (σ _).isLt _ (σ _).isLt (f12_ne_of_edge σ he)).1

theorem f12x_perm {g : GramEntries} (hg : UnitDiagonalSymmetric g) (σ : Equiv.Perm (Fin 5))
    {e : ℕ} (he : e < 10) : f12x (fun i j => g (σ i) (σ j)) e = f12x g (f12eact σ e) := by
  obtain ⟨-, hk⟩ := f12_tab _ (σ (f12fin (f12eA e))).isLt _ (σ (f12fin (f12eB e))).isLt
    (f12_ne_of_edge σ he)
  unfold f12x f12eact
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, f12fin_val, f12fin_val]
  · rw [h1, h2, f12fin_val, f12fin_val, hg.2]

theorem f12eact_mul (σ τ : Equiv.Perm (Fin 5)) {e : ℕ} (he : e < 10) :
    f12eact (σ * τ) e = f12eact σ (f12eact τ e) := by
  obtain ⟨-, hk⟩ := f12_tab _ (τ (f12fin (f12eA e))).isLt _ (τ (f12fin (f12eB e))).isLt
    (f12_ne_of_edge τ he)
  unfold f12eact
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, f12fin_val, f12fin_val]
  · rw [h1, h2, f12fin_val, f12fin_val, f12_symm _ (σ _).isLt _ (σ _).isLt]

theorem f12eact_one {e : ℕ} (he : e < 10) : f12eact 1 e = e := by
  obtain ⟨ha, hb, -, hidx⟩ := f12_edge e he
  unfold f12eact
  rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply, f12fin_val' ha, f12fin_val' hb, hidx]

end

/-! ### Orbit invariance -/

noncomputable section

/-- Sum over the orbit of `S₅`. -/
def f12sym (P : F12Poly) (x : ℕ → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 5), f12eval (fun e => x (f12eact σ e)) P

theorem f12eval_single (x : ℕ → ℝ) (m : List ℕ) : f12eval x [(1, m)] = f12mono x m := by
  simp [f12eval]

theorem f12sym_expand (P : F12Poly) (x : ℕ → ℝ) :
    f12sym P x = (P.map fun p => (p.1 : ℝ) * f12sym [(1, p.2)] x).sum := by
  induction P with
  | nil => simp [f12sym, f12eval]
  | cons p P ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    unfold f12sym
    simp only [f12eval_cons, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [f12eval]

theorem f12sym_single_perm (x : ℕ → ℝ) {l l' : List ℕ} (h : l.Perm l') :
    f12sym [(1, l)] x = f12sym [(1, l')] x := by
  unfold f12sym
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [f12eval_single, f12eval_single]
  exact (h.map _).prod_eq

theorem f12sym_mono_perm (x : ℕ → ℝ) (τ : Equiv.Perm (Fin 5)) {m : List ℕ}
    (hm : ∀ e ∈ m, e < 10) : f12sym [(1, m.map (f12eact τ))] x = f12sym [(1, m)] x := by
  unfold f12sym
  have h : ∀ σ : Equiv.Perm (Fin 5), f12eval (fun e => x (f12eact σ e)) [(1, m.map (f12eact τ))] =
      f12eval (fun e => x (f12eact (σ * τ) e)) [(1, m)] := by
    intro σ
    rw [f12eval_single, f12eval_single]
    unfold f12mono
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp_apply, f12eact_mul σ τ (hm e he)]
  rw [Finset.sum_congr rfl fun σ _ => h σ]
  exact Equiv.sum_comp (Equiv.mulRight τ) (fun σ => f12eval (fun e => x (f12eact σ e)) [(1, m)])

/-! ### Sorted monomials and the orbit table -/

theorem f12_mem_sortedFrom : ∀ (d k : ℕ) (l : List ℕ), l.length = d → l.Pairwise (· ≤ ·) →
    (∀ x ∈ l, k ≤ x ∧ x < 10) → l ∈ f12sortedFrom k d
  | 0, k, l, hl, _, _ => by
    rw [List.eq_nil_of_length_eq_zero hl]
    simp [f12sortedFrom]
  | d + 1, k, [], hl, _, _ => by simp at hl
  | d + 1, k, a :: t, hl, hs, hb => by
    have ha := hb a (List.mem_cons_self ..)
    have hs' := List.pairwise_cons.1 hs
    have ht : t ∈ f12sortedFrom a d :=
      f12_mem_sortedFrom d a t (by simpa using hl) hs'.2
        (fun x hx => ⟨hs'.1 x hx, (hb x (List.mem_cons_of_mem _ hx)).2⟩)
    simp only [f12sortedFrom, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    exact ⟨a, ⟨ha.1, by omega⟩, t, ht, rfl⟩

theorem f12_mem_allMonos {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) (hb : ∀ x ∈ l, x < 10)
    (hlen : l.length ≤ 4) : l ∈ f12allMonos := by
  unfold f12allMonos
  rw [List.mem_flatMap]
  exact ⟨l.length, List.mem_range.2 (by omega),
    f12_mem_sortedFrom _ 0 l rfl hs fun x hx => ⟨Nat.zero_le _, hb x hx⟩⟩

theorem f12_sort_sort (m : List ℕ) : f12sort (f12sort m) = f12sort m :=
  List.Pairwise.insertionSort_eq (List.pairwise_insertionSort _ m)

theorem f12_orbit_sort (m : List ℕ) : f12orbit (f12sort m) = f12orbit m := by
  unfold f12orbit
  rw [f12_sort_sort]

theorem f12_table {s : List ℕ} (hs : s ∈ f12allMonos) {k : ℕ} (hk : f12orbit s = some k) :
    ∃ v ∈ f12perms, f12isPerm v = true ∧ f12sort (s.map (f12eactV v)) = f12reps.getD k [] := by
  have h := f12_tableOk
  unfold f12tableOk at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  have h2 := h.2 s hs
  unfold f12orbit at hk
  rcases hfind : f12trie.find 0 (f12sort s) with _ | ⟨k', w⟩
  · rw [hfind] at hk
    exact absurd hk (by simp)
  rw [hfind] at hk h2
  dsimp only at hk h2
  by_cases hk29 : k' < 29
  · rw [ite_eq_left hk29] at hk
    cases hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
    obtain ⟨⟨-, hw⟩, hrep⟩ := h2
    have hwl : w < f12perms.length := by rw [show f12perms.length = 120 from rfl]; exact hw
    have hmem : f12perms.getD w [] ∈ f12perms := by
      rw [List.getD_eq_getElem _ _ hwl]
      exact List.getElem_mem hwl
    exact ⟨_, hmem, h.1 _ hmem, hrep⟩
  · rw [ite_eq_right hk29] at hk
    exact absurd hk (by simp)

theorem f12_perm_of_vec {v : List ℕ} (hv : f12isPerm v = true) :
    ∃ τ : Equiv.Perm (Fin 5), ∀ e < 10, f12eact τ e = f12eactV v e := by
  simp only [f12isPerm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hlen, hlt⟩, hnd⟩ := hv
  have hget : ∀ i : Fin 5, v.getD i 0 < 5 := by
    intro i
    have hi : (i : ℕ) < v.length := by rw [hlen]; exact i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    exact hlt _ (List.getElem_mem hi)
  let φ : Fin 5 → Fin 5 := fun i => f12fin (v.getD i 0)
  have hval : ∀ i : Fin 5, (φ i : ℕ) = v.getD i 0 := fun i => f12fin_val' (hget i)
  have hinj : Function.Injective φ := by
    intro i j hij
    have h := congrArg Fin.val hij
    rw [hval, hval] at h
    have hi : (i : ℕ) < v.length := by rw [hlen]; exact i.isLt
    have hj : (j : ℕ) < v.length := by rw [hlen]; exact j.isLt
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
    exact Fin.ext ((hnd.getElem_inj_iff).1 h)
  refine ⟨Equiv.ofBijective φ (Finite.injective_iff_bijective.1 hinj), fun e he => ?_⟩
  obtain ⟨ha, hb, -, -⟩ := f12_edge e he
  simp only [f12eact, f12eactV, Equiv.ofBijective_apply, hval, f12fin_val' ha, f12fin_val' hb]

/-- Every monomial has the same orbit sum as its tabulated representative. -/
theorem f12_orbit_sym (x : ℕ → ℝ) {m : List ℕ} (hlen : m.length ≤ 4) (hlt : ∀ e ∈ m, e < 10)
    {k : ℕ} (hk : f12orbit m = some k) :
    f12sym [(1, m)] x = f12sym [(1, f12reps.getD k [])] x := by
  have hperm : (f12sort m).Perm m := List.perm_insertionSort _ _
  have hsorted : (f12sort m).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hslt : ∀ e ∈ f12sort m, e < 10 := fun e he => hlt e (hperm.subset he)
  have hsmem : f12sort m ∈ f12allMonos :=
    f12_mem_allMonos hsorted hslt (by rw [hperm.length_eq]; exact hlen)
  have hk' : f12orbit (f12sort m) = some k := by rw [f12_orbit_sort]; exact hk
  obtain ⟨v, -, hv, hrep⟩ := f12_table hsmem hk'
  obtain ⟨τ, hτ⟩ := f12_perm_of_vec hv
  rw [f12sym_single_perm x hperm.symm, ← f12sym_mono_perm x τ hslt,
    List.map_congr_left fun e he => hτ e (hslt e he), ← hrep]
  exact f12sym_single_perm x (List.perm_insertionSort _ _).symm

/-! ### Soundness of the orbit sums -/

def f12vdot : List ℤ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | a :: l, T => a * T 0 + f12vdot l fun k => T (k + 1)

theorem f12vdot_upd : ∀ (l : List ℤ) (k : ℕ) (c : ℤ) (T : ℕ → ℝ), k < l.length →
    f12vdot (f12upd l k c) T = f12vdot l T + c * T k
  | [], _, _, _, h => absurd h (by simp)
  | a :: l, 0, c, T, _ => by
    simp only [f12upd, f12vdot]
    push_cast
    ring
  | a :: l, k + 1, c, T, h => by
    simp only [f12upd, f12vdot]
    rw [f12vdot_upd l k c _ (by simpa using h)]
    ring

theorem f12upd_length : ∀ (l : List ℤ) (k : ℕ) (c : ℤ), (f12upd l k c).length = l.length
  | [], _, _ => rfl
  | a :: l, 0, c => rfl
  | a :: l, k + 1, c => by simp [f12upd, f12upd_length l k c]

theorem f12orbit_lt {m : List ℕ} {k : ℕ} (h : f12orbit m = some k) : k < 29 := by
  unfold f12orbit at h
  rcases hfind : f12trie.find 0 (f12sort m) with _ | ⟨k', w⟩
  · rw [hfind] at h
    exact absurd h (by simp)
  rw [hfind] at h
  dsimp only at h
  by_cases hk29 : k' < 29
  · rw [ite_eq_left hk29] at h
    cases h
    exact hk29
  · rw [ite_eq_right hk29] at h
    exact absurd h (by simp)

theorem f12vdot_replicate (n : ℕ) (T : ℕ → ℝ) : f12vdot (List.replicate n 0) T = 0 := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, f12vdot, ih]

theorem f12_foldl (T : ℕ → ℝ) : ∀ (P : F12Poly) (acc : List ℤ), acc.length = 29 →
    (∀ p ∈ P, (f12orbit p.2).isSome) →
    f12vdot (P.foldl f12step acc) T =
      f12vdot acc T + (P.map fun p => (p.1 : ℝ) * T ((f12orbit p.2).getD 0)).sum
  | [], acc, _, _ => by simp
  | p :: P, acc, hacc, hP => by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hP p (List.mem_cons_self ..))
    have hstep : f12step acc p = f12upd acc k p.1 := by simp [f12step, hk]
    rw [List.foldl_cons, f12_foldl T P (f12step acc p)
      (by rw [hstep, f12upd_length]; exact hacc) (fun q hq => hP q (List.mem_cons_of_mem _ hq)),
      hstep, f12vdot_upd _ _ _ _ (by rw [hacc]; exact f12orbit_lt hk), List.map_cons,
      List.sum_cons, hk, Option.getD_some]
    ring

theorem f12_valid_spec {P : F12Poly} (hP : f12valid P = true) :
    ∀ p ∈ P, p.2.length ≤ 4 ∧ (∀ e ∈ p.2, e < 10) ∧ (f12orbit p.2).isSome := by
  intro p hp
  have h := List.all_eq_true.1 hP p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun e he => by simpa using h.1.2 e he, h.2⟩

theorem f12_accum_sym {P : F12Poly} (hP : f12valid P = true) (x : ℕ → ℝ) :
    f12sym P x = f12vdot (f12accum P) fun k => f12sym [(1, f12reps.getD k [])] x := by
  have hv := f12_valid_spec hP
  unfold f12accum
  rw [f12_foldl _ P _ (List.length_replicate ..) (fun p hp => (hv p hp).2.2), f12vdot_replicate,
    zero_add, f12sym_expand]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hv p hp).2.2
  rw [hk, Option.getD_some, f12_orbit_sym x (hv p hp).1 (hv p hp).2.1 hk]

end

/-! ### The certificate as `GramSOSTerm`s -/

def f12emb (l : List ℕ) : Fin 4 ↪ Fin 5 :=
  if l = [0, 1, 2, 4] then ⟨![0, 1, 2, 4], by decide⟩ else ⟨![0, 1, 2, 3], by decide⟩

def F12Entry.miOk : F12Entry → Bool
  | .mi _ rows cols _ => rows == [0, 1, 2, 3] && (cols == [0, 1, 2, 3] || cols == [0, 1, 2, 4])
  | _ => true

def F12Entry.wOk : F12Entry → Bool
  | .sc w _ => decide (0 ≤ w)
  | .cr w _ => decide (0 ≤ w)
  | .mi _ _ _ _ => true

theorem f12_miOk : f12cert.all F12Entry.miOk = true := by decide_cbv

theorem f12_wOk : f12cert.all F12Entry.wOk = true := by decide_cbv

noncomputable section

def F12Entry.term : F12Entry → GramSOSTerm
  | .sc w V => .scalar w [] fun g => f12eval (f12x g) V
  | .cr w ent => .cross w [] fun g e => f12eval (f12x g) (f12coef ent (f12eIdx e.1 e.2))
  | .mi w rows cols s => .minor w (f12emb rows) (f12emb cols) fun _ => (s : ℝ)

/-- The 28 certificate terms. -/
def f12terms : List GramSOSTerm := f12cert.map F12Entry.term

theorem f12vdot_eq : ∀ (l : List ℤ) (T : ℕ → ℝ),
    f12vdot l T = ∑ k ∈ Finset.range l.length, (l.getD k 0 : ℝ) * T k
  | [], T => by simp [f12vdot]
  | a :: l, T => by
    rw [f12vdot, f12vdot_eq l, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem f12accum_length (P : F12Poly) : (f12accum P).length = 29 := by
  suffices h : ∀ (P : F12Poly) (acc : List ℤ), (P.foldl f12step acc).length = acc.length by
    unfold f12accum
    rw [h]
    simp
  intro P
  induction P with
  | nil => intro acc; rfl
  | cons p P ih =>
    intro acc
    rw [List.foldl_cons, ih]
    unfold f12step
    split <;> simp [f12upd_length]

theorem f12_check_spec :
    f12valid f12rig = true ∧ f12valid f12lhs = true ∧ (∀ E ∈ f12cert, f12valid E.poly = true) ∧
      ∀ k < 29, f12eps * ((f12accum f12rig).getD k 0 : ℚ) +
          (f12cert.map fun E => E.weight * ((f12accum E.poly).getD k 0 : ℚ)).sum =
        ((f12accum f12lhs).getD k 0 : ℚ) := by
  have h := f12_checkOk
  unfold f12check at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem f12_list_fin_comm (L : List F12Entry) (a : F12Entry → ℕ → ℝ) (w : F12Entry → ℝ)
    (T : ℕ → ℝ) :
    (L.map fun E => w E * ∑ k ∈ Finset.range 29, a E k * T k).sum =
      ∑ k ∈ Finset.range 29, (L.map fun E => w E * a E k).sum * T k := by
  induction L with
  | nil => simp
  | cons E L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

/-- The orbit-sum identity of the certificate, for every assignment of the edge variables. -/
theorem f12_core (x : ℕ → ℝ) :
    (f12eps : ℝ) * f12sym f12rig x + (f12cert.map fun E => (E.weight : ℝ) * f12sym E.poly x).sum =
      f12sym f12lhs x := by
  obtain ⟨hR, hL, hC, hk⟩ := f12_check_spec
  have hE : (f12cert.map fun E => (E.weight : ℝ) * f12sym E.poly x) =
      f12cert.map fun E => (E.weight : ℝ) * ∑ k ∈ Finset.range 29,
        ((f12accum E.poly).getD k 0 : ℝ) * f12sym [(1, f12reps.getD k [])] x := by
    refine List.map_congr_left fun E hE' => ?_
    rw [f12_accum_sym (hC E hE'), f12vdot_eq, f12accum_length]
  rw [hE, f12_list_fin_comm, f12_accum_sym hR, f12_accum_sym hL, f12vdot_eq, f12vdot_eq,
    f12accum_length, f12accum_length, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk' => ?_
  have h := congrArg (fun q : ℚ => (q : ℝ)) (hk k (Finset.mem_range.1 hk'))
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_intCast, Rat.cast_list_sum, List.map_map] at h
  rw [← h]
  simp only [Function.comp_def, Rat.cast_mul, Rat.cast_intCast]
  ring

end

/-! ### Gram entries and the certificate terms -/

noncomputable section

theorem f12_pairs :
    pairs = (Finset.range 10).image fun k => (f12fin (f12eA k), f12fin (f12eB k)) := by
  decide

theorem f12_pairs_inj : ∀ k < 10, ∀ l < 10,
    (f12fin (f12eA k), f12fin (f12eB k)) = (f12fin (f12eA l), f12fin (f12eB l)) → k = l := by
  decide

theorem f12_pairs_sum (F : GramEdge → ℝ) :
    ∑ e ∈ pairs, F e = ∑ k ∈ Finset.range 10, F (f12fin (f12eA k), f12fin (f12eB k)) := by
  rw [f12_pairs, Finset.sum_image]
  intro k hk l hl hkl
  exact f12_pairs_inj k (Finset.mem_range.1 hk) l (Finset.mem_range.1 hl) hkl

theorem f12_det {g : GramEntries} (hg : UnitDiagonalSymmetric g) {cols : List ℕ}
    (hc : cols = [0, 1, 2, 3] ∨ cols = [0, 1, 2, 4]) :
    (Matrix.of fun i j => g (f12emb [0, 1, 2, 3] i) (f12emb cols j)).det =
      f12eval (f12x g) (f12minorPoly [0, 1, 2, 3] cols) := by
  have hr : f12emb [0, 1, 2, 3] = ⟨![0, 1, 2, 3], by decide⟩ := rfl
  have h4 : List.range 4 = [0, 1, 2, 3] := rfl
  rcases hc with rfl | rfl
  · have : f12emb [0, 1, 2, 3] = ⟨![0, 1, 2, 3], by decide⟩ := hr
    rw [this]
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_unique, Fin.sum_univ_zero]
    simp only [f12_gP hg]
    simp [f12minorPoly, f12perm4, f12pmul, f12smul, f12gP, f12eIdx, f12eTab, f12eval, f12mono,
      Matrix.submatrix, Fin.succAbove, Fin.castSucc, Fin.succ, h4]
    ring
  · have h2 : f12emb [0, 1, 2, 4] = ⟨![0, 1, 2, 4], by decide⟩ := rfl
    rw [hr, h2]
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_unique, Fin.sum_univ_zero]
    simp only [f12_gP hg]
    simp [f12minorPoly, f12perm4, f12pmul, f12smul, f12gP, f12eIdx, f12eTab, f12eval, f12mono,
      Matrix.submatrix, Fin.succAbove, Fin.castSucc, Fin.succ, h4]
    ring

end

noncomputable section

theorem f12_idx_edge {k : ℕ} (hk : k < 10) :
    f12eIdx (f12fin (f12eA k) : ℕ) (f12fin (f12eB k) : ℕ) = k := by
  obtain ⟨ha, hb, -, h⟩ := f12_edge k hk
  rw [f12fin_val' ha, f12fin_val' hb, h]

theorem f12_crossDot {g : GramEntries} (hg : UnitDiagonalSymmetric g) {k l : ℕ} (hk : k < 10)
    (hl : l < 10) :
    gramCrossDot g (f12fin (f12eA k), f12fin (f12eB k)) (f12fin (f12eA l), f12fin (f12eB l)) =
      f12eval (f12x g) (f12crossP k l) := by
  obtain ⟨hak, hbk, -, -⟩ := f12_edge k hk
  obtain ⟨hal, hbl, -, -⟩ := f12_edge l hl
  simp only [gramCrossDot, f12crossP, f12eval_append, f12eval_neg, f12eval_pmul, f12_gP hg,
    f12fin_val' hak, f12fin_val' hbk, f12fin_val' hal, f12fin_val' hbl]
  ring

theorem f12_sc_eval (g : GramEntries) (w : ℚ) (V : F12Poly) :
    (F12Entry.sc w V).term.eval g = (w : ℝ) * f12eval (f12x g) (f12pmul V V) := by
  simp only [F12Entry.term, GramSOSTerm.eval, gramWeight, List.map_nil, List.prod_nil, mul_one,
    f12eval_pmul, sq]

theorem f12_cr_eval {g : GramEntries} (hg : UnitDiagonalSymmetric g) (w : ℚ)
    (ent : List (ℕ × ℤ × List ℕ)) :
    (F12Entry.cr w ent).term.eval g = (w : ℝ) * f12eval (f12x g) (f12crossPoly (f12coef ent)) := by
  simp only [F12Entry.term, GramSOSTerm.eval, gramWeight, List.map_nil, List.prod_nil, mul_one]
  refine congrArg _ ?_
  rw [f12_pairs_sum, f12crossPoly, f12eval_flatMap, f12_list_range_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [f12_pairs_sum, f12eval_flatMap, f12_list_range_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hk' := Finset.mem_range.1 hk
  have hl' := Finset.mem_range.1 hl
  rw [f12eval_pmul, f12eval_pmul, f12_crossDot hg hk' hl', f12_idx_edge hk', f12_idx_edge hl']

theorem f12_entry_eval {g : GramEntries} (hg : UnitDiagonalSymmetric g) (E : F12Entry)
    (hE : E.miOk = true) : E.term.eval g = (E.weight : ℝ) * f12eval (f12x g) E.poly := by
  cases E with
  | sc w V => exact f12_sc_eval g w V
  | cr w ent => exact f12_cr_eval hg w ent
  | mi w rows cols s =>
    simp only [F12Entry.miOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hE
    obtain ⟨rfl, hc⟩ := hE
    simp only [F12Entry.term, GramSOSTerm.eval, F12Entry.weight, F12Entry.poly]
    rw [f12_det hg hc]
    push_cast
    ring

theorem f12_terms_eval {g : GramEntries} (hg : UnitDiagonalSymmetric g) :
    (f12terms.map (GramSOSTerm.eval g)).sum =
      (f12cert.map fun E => (E.weight : ℝ) * f12eval (f12x g) E.poly).sum := by
  unfold f12terms
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun E hE =>
    f12_entry_eval hg E (List.all_eq_true.1 f12_miOk E hE))

theorem f12_rig_eval {g : GramEntries} (hg : UnitDiagonalSymmetric g) :
    rigiditySquares g = f12eval (f12x g) f12rig := by
  unfold rigiditySquares f12rig
  rw [f12eval_append, f12eval_pmul, f12eval_pmul, Fin.sum_univ_five]
  simp only [f12_gP hg]
  simp [f12gP, f12eIdx, f12eTab, f12eval, f12mono]
  ring

theorem f12_lhs_formula (y : ℕ → ℝ) :
    f12eval y f12lhs =
      ∑ k ∈ Finset.range 10, (16 * y k ^ 4 + 48 * y k ^ 3 + 68 * y k ^ 2 + 72 * y k) + 108 := by
  rw [f12lhs, f12eval_append, f12eval_flatMap, f12_list_range_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by simp [f12eval, f12mono]; ring
  · simp [f12eval, f12mono]

theorem f12_lhs_eval (g : GramEntries) :
    gramEnergy mixedKernel g - (mixedKernel 0 + 3 * mixedKernel 1 + 6 * mixedKernel 2) =
      f12eval (f12x g) f12lhs := by
  unfold gramEnergy
  rw [f12_pairs_sum, f12_lhs_formula]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [mixedKernel, f12x]
  ring

theorem f12_lhs_sym (x : ℕ → ℝ) (σ : Equiv.Perm (Fin 5)) :
    f12eval (fun e => x (f12eact σ e)) f12lhs = f12eval x f12lhs := by
  rw [f12_lhs_formula, f12_lhs_formula]
  congr 1
  refine Finset.sum_nbij' (f12eact σ) (f12eact σ⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_coe.2 (Finset.mem_range.2 (f12eact_lt σ (Finset.mem_range.1 ha)))
  · intro a ha
    exact Finset.mem_coe.2 (Finset.mem_range.2 (f12eact_lt σ⁻¹ (Finset.mem_range.1 ha)))
  · intro a ha
    have ha' := Finset.mem_range.1 ha
    rw [← f12eact_mul σ⁻¹ σ ha', inv_mul_cancel, f12eact_one ha']
  · intro a ha
    have ha' := Finset.mem_range.1 ha
    rw [← f12eact_mul σ σ⁻¹ ha', mul_inv_cancel, f12eact_one ha']
  · intro a _
    rfl

theorem f12_sum_list_comm (L : List F12Entry) (F : F12Entry → Equiv.Perm (Fin 5) → ℝ)
    (w : F12Entry → ℝ) :
    ∑ σ : Equiv.Perm (Fin 5), (L.map fun E => w E * F E σ).sum =
      (L.map fun E => w E * ∑ σ, F E σ).sum := by
  induction L with
  | nil => simp
  | cons E L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, Finset.mul_sum]

/-- The certified identity `GramSOSIdentity` for the mixed kernel. -/
theorem f12_identity : GramSOSIdentity mixedKernel f12eps f12terms := by
  intro g hg
  obtain ⟨hR, -, hC, -⟩ := f12_check_spec
  rw [f12_lhs_eval g]
  unfold gramOrbitAverage
  have key : ∀ σ : Equiv.Perm (Fin 5),
      (f12eps : ℝ) * rigiditySquares (fun i j => g (σ i) (σ j)) +
          (f12terms.map (GramSOSTerm.eval fun i j => g (σ i) (σ j))).sum =
        (f12eps : ℝ) * f12eval (fun e => f12x g (f12eact σ e)) f12rig +
          (f12cert.map fun E =>
            (E.weight : ℝ) * f12eval (fun e => f12x g (f12eact σ e)) E.poly).sum := by
    intro σ
    have hgσ : UnitDiagonalSymmetric fun i j => g (σ i) (σ j) :=
      ⟨fun i => hg.1 _, fun i j => hg.2 _ _⟩
    have hcongr : ∀ {P : F12Poly}, f12valid P = true →
        f12eval (f12x fun i j => g (σ i) (σ j)) P = f12eval (fun e => f12x g (f12eact σ e)) P :=
      fun hP => f12eval_congr fun p hp e he => f12x_perm hg σ ((f12_valid_spec hP p hp).2.1 e he)
    rw [f12_rig_eval hgσ, f12_terms_eval hgσ, hcongr hR]
    exact congrArg _ (congrArg List.sum (List.map_congr_left fun E hE => by rw [hcongr (hC E hE)]))
  rw [Finset.sum_congr rfl fun σ _ => key σ, Finset.sum_add_distrib, ← Finset.mul_sum,
    f12_sum_list_comm]
  have hcore := f12_core (f12x g)
  unfold f12sym at hcore
  rw [hcore, Finset.sum_congr rfl fun σ _ => f12_lhs_sym (f12x g) σ, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

end

/-- F-12. The mixed quartic kernel is sharply minimized by the triangular bipyramid. -/
theorem f12 : MixedKernelBound := by
  intro X hX
  have hnn : ∀ term ∈ f12terms, term.hasNonnegativeWeight := by
    intro t ht
    obtain ⟨E, hE, rfl⟩ := List.mem_map.1 ht
    have h := List.all_eq_true.1 f12_wOk E hE
    cases E with
    | sc w V =>
      simp only [F12Entry.wOk, decide_eq_true_eq] at h
      exact h
    | cr w ent =>
      simp only [F12Entry.wOk, decide_eq_true_eq] at h
      exact h
    | mi w rows cols s => trivial
  exact f11.certified mixedKernel f12eps f12terms (by norm_num [f12eps]) hnn f12_identity X hX

end FivePointMonotone.Solutions.Foundation
