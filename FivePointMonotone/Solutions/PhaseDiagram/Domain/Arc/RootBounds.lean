import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Secants

/-!
# Invariance, comparison and transfer for the implicit equations

The first preconditioned equation is strictly increasing in the first
coordinate. Eliminating this coordinate from the two secant equations
then determines the order of the exponents at any two joint zeros.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open Set
noncomputable section

def row (p q x y z : ℝ) := p*H x y z + q*G x y z

def ZeroAt (x y z : ℝ) : Prop := H x y z = 0 ∧ G x y z = 0

variable {a b l u d v p q r t x y z X Y Z : ℝ}

namespace Valid
variable (h : Valid a b l u d v p q r t)
include h

lemma center : Inside a b l u d v a b l :=
  ⟨by simpa using h.up.le, by simpa using h.dp.le, by simpa using h.vp.le⟩

private lemma update (hi : Inside a b l u d v x y z) :
    ∃ ha hb hl ga gb gl, Slopes a b l u d v ha hb hl ga gb gl ∧
      x-row p q x y z-a = stepA a b l p q ha hb hl ga gb gl (x-a) (y-b) (z-l) ∧
      z-row r t x y z-l = stepL a b l r t ha hb hl ga gb gl (x-a) (y-b) (z-l) := by
  obtain ⟨ha,hb,hl,ga,gb,gl,hj,h₁,h₂⟩ := secants h.center hi
  refine ⟨ha,hb,hl,ga,gb,gl,hj,?_,?_⟩
  · unfold row stepA
    linear_combination -p*h₁ - q*h₂
  · unfold row stepL
    linear_combination -r*h₁ - t*h₂

lemma invariant (hi : Inside a b l u d v x y z) :
    |x-row p q x y z-a| ≤ u ∧ |z-row r t x y z-l| ≤ v := by
  obtain ⟨ha,hb,hl,ga,gb,gl,hj,e₁,e₂⟩ := h.update hi
  rw [e₁,e₂]
  exact h.maps _ _ _ _ _ _ hj _ _ _ hi.fst hi.snd hi.last

lemma transfer {a' l' u' v' : ℝ} (ht : Transfer a b l u d v p q r t a' l' u' v')
    (hi : Inside a b l u d v x (b+d) z) (hz : ZeroAt x (b+d) z) :
    |x-a'| ≤ u' ∧ |z-l'| ≤ v' := by
  obtain ⟨ha,hb,hl,ga,gb,gl,hj,e₁,e₂⟩ := h.update hi
  have he := ht _ _ _ _ _ _ hj _ _ hi.fst hi.last
  rw [show b+d-b = d by ring] at e₁ e₂
  rw [← e₁,← e₂] at he
  simpa only [row,hz.1,hz.2,mul_zero,zero_add,sub_zero,add_sub_cancel] using he

lemma row_mono (hy : |y-b| ≤ d) (hz : |z-l| ≤ v) :
    StrictMonoOn (fun x => row p q x y z) (Icc (a-u) (a+u)) := by
  intro x hx X hX hlt
  obtain ⟨ha,hb,hl,ga,gb,gl,hj,e₁,e₂⟩ := secants
    (show Inside a b l u d v x y z from ⟨in_window.mpr hx,hy,hz⟩)
    (show Inside a b l u d v X y z from ⟨in_window.mpr hX,hy,hz⟩)
  have hs := (h.signs _ _ _ _ _ _ hj).1
  change row p q x y z < row p q X y z
  unfold row
  have he : p*H X y z + q*G X y z - (p*H x y z + q*G x y z) = (p*ha+q*ga)*(X-x) := by
    linear_combination p*e₁ + q*e₂
  exact sub_pos.mp (he.symm ▸ mul_pos hs (sub_pos.mpr hlt))

private lemma compare (h₁ : Inside a b l u d v x y z) (h₂ : Inside a b l u d v X Y Z)
    (e₁ : ZeroAt x y z) (e₂ : ZeroAt X Y Z) :
    (y = Y → x = X ∧ z = Z) ∧ (y < Y → z < Z) := by
  obtain ⟨ha,hb,hl,ga,gb,gl,hj,E,F⟩ := secants h₁ h₂
  obtain ⟨_,hdet,hs⟩ := h.signs _ _ _ _ _ _ hj
  rw [e₂.1,e₁.1,sub_zero] at E
  rw [e₂.2,e₁.2,sub_zero] at F
  have eq : (ha*gl-hl*ga)*(Z-z) = (hb*ga-ha*gb)*(Y-y) := by
    linear_combination ga*E - ha*F
  constructor
  · intro hxy
    have hz : Z-z = 0 := (mul_eq_zero.mp (eq.trans (by rw [hxy,sub_self,mul_zero]))).resolve_left
      hdet.ne
    have hx : (ha*gl-hl*ga)*(X-x) = 0 := by
      rw [hxy] at E F
      linear_combination hl*F - gl*E
    exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdet.ne)).symm,
      (sub_eq_zero.mp hz).symm⟩
  · intro hxy
    have hneg := mul_neg_of_neg_of_pos hs (sub_pos.mpr hxy)
    exact sub_pos.mp (pos_of_mul_neg_right (eq.trans_lt hneg) hdet.le)

lemma unique (h₁ : Inside a b l u d v x y z) (h₂ : Inside a b l u d v X y Z)
    (e₁ : ZeroAt x y z) (e₂ : ZeroAt X y Z) : x = X ∧ z = Z :=
  (h.compare h₁ h₂ e₁ e₂).1 rfl

lemma increasing (h₁ : Inside a b l u d v x y z) (h₂ : Inside a b l u d v X Y Z)
    (e₁ : ZeroAt x y z) (e₂ : ZeroAt X Y Z) (hy : y < Y) : z < Z :=
  (h.compare h₁ h₂ e₁ e₂).2 hy

end Valid
end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
