import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Chain

/-!
# Verification in batches

A join checks the one adjacent pair omitted by the two batch checks.
Consequently an assembled proof does not repeat any interior computation.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc

def bridge (xs ys : List Cell) : Bool :=
  match xs.getLast?, ys.head? with
  | some x, some y => link x y
  | _, _ => false

private theorem links_append {xs ys : List Cell}
    (hx : links xs = true) (hy : links ys = true) (h : bridge xs ys = true) :
    links (xs ++ ys) = true := by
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
    (hx : checkChain test lo mid xs = true) (hy : checkChain test mid hi ys = true)
    (h : bridge xs ys = true) : checkChain test lo hi (xs ++ ys) = true := by
  have hxs : xs ≠ [] := by intro e; subst xs; simp [checkChain] at hx
  have hys : ys ≠ [] := by intro e; subst ys; simp [checkChain] at hy
  simp only [checkChain, Bool.and_eq_true] at hx hy ⊢
  rw [List.head?_append_of_ne_nil _ hxs, List.getLast?_append_of_ne_nil _ hys,
    List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨hx.1.1.1,hy.1.1.2⟩,hx.1.2,hy.1.2⟩,links_append hx.2 hy.2 h⟩

/-- Compressed decimal input. b and d have seven decimal places, and
the centre, radii and inverse matrix have thirteen decimal places. -/
def chart (b d a u l v p q r t : ℤ) : Cell :=
  ⟨b*10^19,d*10^19,a*10^13,u*10^13,l*10^13,v*10^13,
    p*10^13,q*10^13,r*10^13,t*10^13⟩

end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
