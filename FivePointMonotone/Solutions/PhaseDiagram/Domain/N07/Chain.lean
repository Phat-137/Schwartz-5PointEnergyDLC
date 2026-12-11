import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Boxes

/-! # Finite adjoining chains of normalized root charts -/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Root.Evaluator
open Arc (Cell)
variable {sys : System} (ev : Evaluator sys)

def link (c e : Cell) : Bool :=
  decide (c.b + c.d = e.b - e.d) && checkTransfer ev c e

def links : List Cell → Bool
  | [] => true
  | [_] => true
  | c :: e :: cs => link ev c e && links (e :: cs)

def checkChain (test : Cell → Bool) (lo hi : ℤ) (cs : List Cell) : Bool :=
  decide (cs.head?.map (fun c => c.b - c.d) = some lo) &&
  decide (cs.getLast?.map (fun c => c.b + c.d) = some hi) &&
  cs.all (fun c => core ev c && test c) && links ev cs

def bridge (xs ys : List Cell) : Bool :=
  match xs.getLast?, ys.head? with
  | some x, some y => link ev x y
  | _, _ => false

private theorem links_append {xs ys : List Cell}
    (hx : links ev xs = true) (hy : links ev ys = true) (h : bridge ev xs ys = true) :
    links ev (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => exact Bool.and_eq_true_iff.mpr ⟨h,hy⟩
    | cons z zs =>
      obtain ⟨hxz,hzs⟩ := Bool.and_eq_true_iff.mp hx
      exact Bool.and_eq_true_iff.mpr ⟨hxz,ih hzs h⟩

theorem checkChain_append {test : Cell → Bool} {lo mid hi : ℤ} {xs ys : List Cell}
    (hx : checkChain ev test lo mid xs = true) (hy : checkChain ev test mid hi ys = true)
    (h : bridge ev xs ys = true) : checkChain ev test lo hi (xs ++ ys) = true := by
  have hxs : xs ≠ [] := by intro e; subst xs; simp [checkChain] at hx
  have hys : ys ≠ [] := by intro e; subst ys; simp [checkChain] at hy
  simp only [checkChain, Bool.and_eq_true] at hx hy ⊢
  rw [List.head?_append_of_ne_nil _ hxs, List.getLast?_append_of_ne_nil _ hys,
    List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨hx.1.1.1,hy.1.1.2⟩,hx.1.2,hy.1.2⟩,links_append ev hx.2 hy.2 h⟩


end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Root.Evaluator
