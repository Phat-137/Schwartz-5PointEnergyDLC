import FivePointMonotone.Solutions.PhaseDiagram.Domain.Bounds

/-!
# Data for an interval Newton chart

Every integer is in units of 1/S. The centre is (a,b,l) and the three
radii are (u,d,v). The two rows (p,q) and (r,t) precondition the equations.
No approximation property of the supplied matrix is assumed.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open Fixed

structure Cell where
  b : ℤ
  d : ℤ
  a : ℤ
  u : ℤ
  l : ℤ
  v : ℤ
  p : ℤ
  q : ℤ
  r : ℤ
  t : ℤ
  deriving Repr

noncomputable def real (i : ℤ) : ℝ := (i : ℝ) / S

def pt (i : ℤ) : Box := ⟨i,i,true⟩
def span (i j : ℤ) : Box := ⟨i-j,i+j,true⟩

noncomputable def Cell.left (c : Cell) := real c.b - real c.d
noncomputable def Cell.right (c : Cell) := real c.b + real c.d
def Cell.X (c : Cell) := span c.a c.u
def Cell.Y (c : Cell) := span c.b c.d
def Cell.Z (c : Cell) := span c.l c.v

lemma real_scale (i : ℤ) : real i * S = i := div_mul_cancel₀ _ Holds.spos.ne'

lemma hold_pt (i : ℤ) : Holds (pt i) (real i) := by
  intro _
  rw [real_scale]
  exact ⟨le_rfl,le_rfl⟩

lemma hold_span {i j : ℤ} {x : ℝ} (h : |x - real i| ≤ real j) :
    Holds (span i j) x := by
  intro _
  rw [abs_le] at h
  have h₁ := mul_le_mul_of_nonneg_right h.1 Holds.spos.le
  have h₂ := mul_le_mul_of_nonneg_right h.2 Holds.spos.le
  rw [neg_mul, sub_mul, real_scale, real_scale] at h₁
  rw [sub_mul, real_scale, real_scale] at h₂
  simp only [span, Int.cast_add, Int.cast_sub]
  constructor <;> linarith only [h₁,h₂]

end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
