import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.RootBounds

/-!
# Existence of the exact root from two scalar intermediate value arguments

For each exponent the first preconditioned row determines a unique depth.
The resulting function is continuous by the closed graph criterion on a
compact range. The second row then changes sign along this graph.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open FivePointMonotone.PhaseDiagram.Domain FivePointMonotone.Foundation Set
noncomputable section

variable {a b l u d v p q r t y : ℝ}

private lemma row_cont {X : Type} [TopologicalSpace X] {x y z : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) (p q : ℝ) :
    Continuous fun w => row p q (x w) (y w) (z w) := by
  simp only [row,H,G,h,gap,energyAt,familyEnergy,depthEnergy,gaussian,endpoint]
  fun_prop

namespace Valid
variable (h : Valid a b l u d v p q r t)
include h

private lemma solve_first (hy : |y-b| ≤ d) (z : Icc (l-v) (l+v)) :
    ∃ x : Icc (a-u) (a+u), row p q x y z = 0 := by
  have hu : a-u ≤ a+u := by linarith only [h.up]
  have hz := in_window.mpr z.property
  have h₁ := (in_window.mp (h.invariant
    ⟨in_window.mpr (left_mem_Icc.mpr hu),hy,hz⟩).1).1
  have h₂ := (in_window.mp (h.invariant
    ⟨in_window.mpr (right_mem_Icc.mpr hu),hy,hz⟩).1).2
  have hc : Continuous (fun x => row p q x y z) :=
    row_cont continuous_id continuous_const continuous_const p q
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hu hc.continuousOn
    (show 0 ∈ Icc _ _ from ⟨by linarith only [h₁],by linarith only [h₂]⟩)
  exact ⟨⟨x,hx⟩,he⟩

private lemma first_curve (hy : |y-b| ≤ d) :
    ∃ A : Icc (l-v) (l+v) → Icc (a-u) (a+u), Continuous A ∧
      ∀ z : Icc (l-v) (l+v), row p q (A z) y z = 0 := by
  choose A hA using h.solve_first hy
  refine ⟨A,continuous_of_isClosed_graph ?_,hA⟩
  have he : Function.graph A =
      {w : Icc (l-v) (l+v) × Icc (a-u) (a+u) | row p q w.2 y w.1 = 0} := by
    ext ⟨z,x⟩
    rw [Function.mem_graph]
    change A z = x ↔ row p q x y z = 0
    refine ⟨fun e => e ▸ hA z, fun e => Subtype.ext ?_⟩
    exact (h.row_mono hy (in_window.mpr z.property)).injOn (A z).property x.property
      ((hA z).trans e.symm)
  rw [he]
  exact isClosed_eq (row_cont (continuous_subtype_val.comp continuous_snd) continuous_const
    (continuous_subtype_val.comp continuous_fst) p q) continuous_const

lemma exists_zero (hy : |y-b| ≤ d) :
    ∃ x z, Inside a b l u d v x y z ∧ ZeroAt x y z := by
  obtain ⟨A,hA,h₁⟩ := h.first_curve hy
  have hz : l-v ≤ l+v := by linarith only [h.vp]
  let z₀ : Icc (l-v) (l+v) := ⟨l-v,left_mem_Icc.mpr hz⟩
  let z₁ : Icc (l-v) (l+v) := ⟨l+v,right_mem_Icc.mpr hz⟩
  have he (z : Icc (l-v) (l+v)) : Inside a b l u d v (A z) y z :=
    ⟨in_window.mpr (A z).property,hy,in_window.mpr z.property⟩
  have hlo : row r t (A z₀) y z₀ ≤ 0 := by
    have h₂ := (in_window.mp (h.invariant (he z₀)).2).1
    change l-v ≤ l-v-row r t (A z₀) y z₀ at h₂
    linarith only [h₂]
  have hhi : 0 ≤ row r t (A z₁) y z₁ := by
    have h₂ := (in_window.mp (h.invariant (he z₁)).2).2
    change l+v-row r t (A z₁) y z₁ ≤ l+v at h₂
    linarith only [h₂]
  have hc : Continuous (fun z : Icc (l-v) (l+v) => row r t (A z) y z) :=
    row_cont (continuous_subtype_val.comp hA) continuous_const continuous_subtype_val r t
  let _ : PreconnectedSpace (Icc (l-v) (l+v)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨z,h₂⟩ := intermediate_value_univ z₀ z₁ hc ⟨hlo,hhi⟩
  have h₃ := h₁ z
  change row r t (A z) y z = 0 at h₂
  unfold row at h₂ h₃
  refine ⟨_,_,he z,?_,?_⟩
  · have hh : (p*t-q*r)*H (A z) y z = 0 := by linear_combination t*h₃ - q*h₂
    exact (mul_eq_zero.mp hh).resolve_left h.inv
  · have hg : (p*t-q*r)*G (A z) y z = 0 := by linear_combination p*h₂ - r*h₃
    exact (mul_eq_zero.mp hg).resolve_left h.inv

end Valid
end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
