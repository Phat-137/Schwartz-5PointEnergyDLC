import FivePointMonotone.Solutions.PhaseDiagram.Domain.N16.Boxes

/-!
# Testing a straight edge of a trapezoid

The first-order terms use the *same* centred parameter. Combining them
before interval evaluation retains the cancellation in the tangent
direction. Only the Hessian is evaluated on the entire bounding box.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N16
open FivePointMonotone.PhaseDiagram.Domain Set Fixed

structure Edge where
  start : ℕ
  stop : ℕ

namespace Edge

def hull (u : Edge) := grid (min u.start u.stop) (max u.start u.stop)
def centre (u : Edge) := (point u.start + point u.stop) / 2
def diff (u : Edge) := point u.stop - point u.start

private def half : Box := ⟨-5*10^25,5*10^25,true⟩
private def quarter : Box := ⟨0,25*10^24,true⟩

def test (u v : Edge) : Box :=
  let a := u.centre
  let b := v.centre
  let x := u.diff
  let y := v.diff
  2*gapBox a b + 2*(gradBox a b*x + gradBox b a*y)*half +
    (pureBox u.hull v.hull*x.pow 2 + 2*mixedBox u.hull v.hull*x*y +
      pureBox v.hull u.hull*y.pow 2)*quarter

noncomputable section

def delta (u : Edge) := coord u.stop - coord u.start
def path (u : Edge) (t : ℝ) := coord u.start + t*u.delta
def span (u : Edge) := Icc (coord (min u.start u.stop)) (coord (max u.start u.stop))

variable {s l t : ℝ} {u v : Edge}

lemma path_mem (u : Edge) (ht : t ∈ Icc (0:ℝ) 1) : u.path t ∈ u.span :=
  in_segment ⟨coord_mono (min_le_left _ _),coord_mono (le_max_left _ _)⟩
    ⟨coord_mono (min_le_right _ _),coord_mono (le_max_right _ _)⟩ ht

lemma path_nn (u : Edge) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ u.path t :=
  (coord_nn _).trans (u.path_mem ht).1

lemma path_le {k : ℕ} (h : u.start ≤ k ∧ u.stop ≤ k)
    (ht : t ∈ Icc (0:ℝ) 1) : u.path t ≤ coord k :=
  (u.path_mem ht).2.trans (coord_mono (max_le h.1 h.2))

lemma path_mono (h : u.start ≤ v.start ∧ u.stop ≤ v.stop)
    (ht : t ∈ Icc (0:ℝ) 1) : u.path t ≤ v.path t := by
  unfold path delta
  linarith only [mul_le_mul_of_nonneg_left (coord_mono h.1) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (coord_mono h.2) ht.1]

private lemma hold_centre (u : Edge) : Holds u.centre (u.path (1/2)) := by
  rw [show u.path (1/2) = (coord u.start + coord u.stop) / 2 by unfold path delta; ring]
  exact ((hold_point _).add (hold_point _)).div Holds.two

private lemma hold_diff (u : Edge) : Holds u.diff u.delta :=
  (hold_point _).sub (hold_point _)

private lemma hold_half (ht : t ∈ Icc (0:ℝ) 1) : Holds half (t-1/2) := by
  apply Holds.input _ _ (show t-1/2 ∈ Icc (-(1/2:ℝ)) (1/2) by
    constructor <;> linarith only [ht.1,ht.2]) <;> norm_num [S]

private lemma hold_quarter (ht : t ∈ Icc (0:ℝ) 1) : Holds quarter ((t-1/2)^2) := by
  have h : (t-1/2)^2 ≤ 1/4 := by
    nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  apply Holds.input _ _ (show (t-1/2)^2 ∈ Icc (0:ℝ) (1/4) from ⟨sq_nonneg _,h⟩) <;>
    norm_num [S]

lemma hold_test (u v : Edge) (hs : Depth s) (hl : Exponent l) (ht : t ∈ Icc (0:ℝ) 1) :
    Holds (u.test v) (2*diagonalGap l s (u.path t,v.path t)) := by
  let a := u.path (1/2)
  let b := v.path (1/2)
  obtain ⟨r,hr,he⟩ := taylor s l a b (u.path t-a) (v.path t-b)
  rw [add_sub_cancel,add_sub_cancel] at he
  have hh : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hA := hold_grid (in_segment (u.path_mem hh) (u.path_mem ht) (Ioo_subset_Icc_self hr))
  have hB := hold_grid (in_segment (v.path_mem hh) (v.path_mem ht) (Ioo_subset_Icc_self hr))
  have ha := u.hold_centre
  have hb := v.hold_centre
  have hx := u.hold_diff
  have hy := v.hold_diff
  have H := ((Holds.two.mul (hold_gap hs hl ha hb)).add
    ((Holds.two.mul (((hold_grad hl ha hb).mul hx).add
      ((hold_grad hl hb ha).mul hy))).mul (hold_half ht))).add
    (((((hold_pure hl hA hB).mul (hx.pow 2)).add
      (((Holds.two.mul (hold_mixed hl hA hB)).mul hx).mul hy)).add
        ((hold_pure hl hB hA).mul (hy.pow 2))).mul (hold_quarter ht))
  rw [he]
  convert H using 1
  · rfl
  unfold quad
  rw [show u.path t-a = u.delta*(t-1/2) by dsimp [a,path]; ring,
    show v.path t-b = v.delta*(t-1/2) by dsimp [b,path]; ring]
  dsimp only [a,b]
  ring

end
end Edge
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N16
