import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Derivatives
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Criteria

/-!
# Secant equations on a rectangular chart

Varying one coordinate at a time gives two exact linear equations for
the displacement of a zero. The six partial derivatives need not be
evaluated at the same point.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open Set
noncomputable section

lemma in_window {x a u : ℝ} : |x-a| ≤ u ↔ x ∈ Icc (a-u) (a+u) := by
  rw [abs_le, mem_Icc]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith only [h,h']

private lemma mean_inc {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    {x y a u : ℝ} (hx : |x-a| ≤ u) (hy : |y-a| ≤ u) (h : x < y) :
    ∃ t, |t-a| ≤ u ∧ f y - f x = g t * (y-x) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  have h₁ := in_window.mp hx
  have h₂ := in_window.mp hy
  exact ⟨t,in_window.mpr ⟨h₁.1.trans ht.1.le,ht.2.le.trans h₂.2⟩,
    ((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩

private lemma mean {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    {x y a u : ℝ} (hx : |x-a| ≤ u) (hy : |y-a| ≤ u) :
    ∃ t, |t-a| ≤ u ∧ f y - f x = g t * (y-x) := by
  rcases lt_trichotomy x y with h | rfl | h
  · exact mean_inc hf hx hy h
  · exact ⟨x,hx,by ring⟩
  · obtain ⟨t,ht,he⟩ := mean_inc hf hy hx h
    exact ⟨t,ht,by linarith only [he]⟩

variable {a b l u d v x y z X Y Z : ℝ}

structure Inside (a b l u d v x y z : ℝ) : Prop where
  fst : |x-a| ≤ u
  snd : |y-b| ≤ d
  last : |z-l| ≤ v

private lemma increments {f fa fb fl : ℝ → ℝ → ℝ → ℝ}
    (ha : ∀ x y z, HasDerivAt (fun t => f t y z) (fa x y z) x)
    (hb : ∀ x y z, HasDerivAt (fun t => f x t z) (fb x y z) y)
    (hl : ∀ x y z, HasDerivAt (f x y) (fl x y z) z)
    (h : Inside a b l u d v x y z) (h' : Inside a b l u d v X Y Z) :
    ∃ i j k, Sample a b l u d v fa i ∧ Sample a b l u d v fb j ∧ Sample a b l u d v fl k ∧
      f X Y Z - f x y z = i*(X-x) + j*(Y-y) + k*(Z-z) := by
  obtain ⟨i,hi,ei⟩ := mean (g := fun t => fa t y z) (fun t => ha t y z) h.fst h'.fst
  obtain ⟨j,hj,ej⟩ := mean (g := fun t => fb X t z) (fun t => hb X t z) h.snd h'.snd
  obtain ⟨k,hk,ek⟩ := mean (hl X Y) h.last h'.last
  exact ⟨_,_,_, ⟨i,y,z,hi,h.snd,h.last,rfl⟩, ⟨X,j,z,h'.fst,hj,h.last,rfl⟩,
    ⟨X,Y,k,h'.fst,h'.snd,hk,rfl⟩,by linarith only [ei,ej,ek]⟩

lemma secants (h : Inside a b l u d v x y z) (h' : Inside a b l u d v X Y Z) :
    ∃ ha hb hl ga gb gl, Slopes a b l u d v ha hb hl ga gb gl ∧
      H X Y Z - H x y z = ha*(X-x) + hb*(Y-y) + hl*(Z-z) ∧
      G X Y Z - G x y z = ga*(X-x) + gb*(Y-y) + gl*(Z-z) := by
  obtain ⟨ha,hb,hl,i,j,k,he⟩ := increments der_Ha der_Hb der_Hl h h'
  obtain ⟨ga,gb,gl,m,n,o,ge⟩ := increments der_Ga der_Gb der_Gl h h'
  exact ⟨ha,hb,hl,ga,gb,gl,⟨i,j,k,m,n,o⟩,he,ge⟩

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
