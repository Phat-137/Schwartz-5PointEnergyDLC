import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.SignsRaw

/-!
# A three-variable polynomial checker with integer endpoints

All coefficient lists start at degree zero. The three nested Horner
passes use the same order for the real polynomial and its enclosure.
Multiplication checks all four corners, including on boxes crossing zero.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open Set

abbrev Table := List (List (List ℤ))

noncomputable def horner {α : Type} (f : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | i :: is => f i + x * horner f x is

noncomputable def poly (p : Table) (x y w : ℝ) : ℝ :=
  horner (horner (horner (fun i : ℤ => (i : ℝ)) w) y) x p

namespace Range

def times (X Y : Range) : Range :=
  ⟨min (min (X.lo*Y.lo) (X.lo*Y.hi)) (min (X.hi*Y.lo) (X.hi*Y.hi)),
    max (max (X.lo*Y.lo) (X.lo*Y.hi)) (max (X.hi*Y.lo) (X.hi*Y.hi))⟩

private lemma corners {x l u a b c : ℝ} (h : a ≤ x ∧ x ≤ b)
    (ha : l ≤ a*c ∧ a*c ≤ u) (hb : l ≤ b*c ∧ b*c ≤ u) :
    l ≤ x*c ∧ x*c ≤ u := by
  rcases le_total 0 c with hc | hc
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right h.1 hc),
      (mul_le_mul_of_nonneg_right h.2 hc).trans hb.2⟩
  exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right h.2 hc),
    (mul_le_mul_of_nonpos_right h.1 hc).trans ha.2⟩

lemma Within.times {X Y : Range} {x y : ℝ} (hx : X.Within x) (hy : Y.Within y) :
    (X.times Y).Within (x*y) := by
  unfold Within
  refine corners hx ?_ ?_ <;> rw [mul_comm _ y] <;>
    refine corners hy ?_ ?_ <;> rw [mul_comm] <;>
    simp only [Range.times,Int.cast_min,Int.cast_max,Int.cast_mul,min_le_iff,le_max_iff,
      le_refl,true_or,or_true,and_self]

def eval {α : Type} (f : α → Range) (X : Range) : List α → Range
  | [] => ⟨0,0⟩
  | i :: is => f i + X.times (eval f X is)

lemma enclosed {α : Type} {X : Range} {x : ℝ} {f : α → Range} {g : α → ℝ}
    (hx : X.Within x) (hf : ∀ i, (f i).Within (g i)) (is : List α) :
    (eval f X is).Within (horner g x is) := by
  induction is with
  | nil => simp [Within,eval,horner]
  | cons i is ih => exact (hf i).add (hx.times ih)

end Range

def polyCheck (p : Table) (x0 x1 y0 y1 w0 w1 : ℤ) : Bool :=
  decide (0 < (Range.eval (Range.eval (Range.eval Range.lit ⟨w0,w1⟩)
    ⟨y0,y1⟩) ⟨x0,x1⟩ p).lo)

theorem polyCheck_sound {p : Table} {x0 x1 y0 y1 w0 w1 : ℤ} {x y w : ℝ}
    (h : polyCheck p x0 x1 y0 y1 w0 w1 = true)
    (hx : x ∈ Icc (x0:ℝ) x1) (hy : y ∈ Icc (y0:ℝ) y1) (hw : w ∈ Icc (w0:ℝ) w1) :
    0 < poly p x y w := by
  have hx' : Range.Within ⟨x0,x1⟩ x := hx
  have hy' : Range.Within ⟨y0,y1⟩ y := hy
  have hw' : Range.Within ⟨w0,w1⟩ w := hw
  have hb := Range.enclosed hx' (Range.enclosed hy'
    (Range.enclosed hw' Range.Within.lit)) p
  refine lt_of_lt_of_le ?_ hb.1
  exact_mod_cast (of_decide_eq_true h)

end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
