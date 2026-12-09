import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.RootExistence

/-!
# Continuous selection of the unique zero on one chart

The graph in three closed intervals is exactly the common zero set.
Compactness of the two output intervals gives continuity.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open FivePointMonotone.PhaseDiagram.Domain FivePointMonotone.Foundation Set
noncomputable section

namespace Valid
variable {a b l u d v p q r t : ℝ} (h : Valid a b l u d v p q r t)
include h

private lemma continuous_pair :
    ∃ f : Icc (b-d) (b+d) → Icc (a-u) (a+u) × Icc (l-v) (l+v),
      Continuous f ∧ ∀ y, ZeroAt (f y).1 y (f y).2 := by
  have hex (y : Icc (b-d) (b+d)) :
      ∃ w : Icc (a-u) (a+u) × Icc (l-v) (l+v), ZeroAt w.1 y w.2 := by
    obtain ⟨x,z,hi,hz⟩ := h.exists_zero (in_window.mpr y.property)
    exact ⟨(⟨x,in_window.mp hi.fst⟩,⟨z,in_window.mp hi.last⟩),hz⟩
  choose f hf using hex
  refine ⟨f,continuous_of_isClosed_graph ?_,hf⟩
  have he : Function.graph f =
      {w : Icc (b-d) (b+d) × Icc (a-u) (a+u) × Icc (l-v) (l+v) |
        ZeroAt w.2.1 w.1 w.2.2} := by
    ext ⟨y,x,z⟩
    rw [Function.mem_graph]
    change f y = (x,z) ↔ ZeroAt x y z
    refine ⟨fun e => by simpa only [e] using hf y,fun e => ?_⟩
    obtain ⟨h₁,h₂⟩ := h.unique
      ⟨in_window.mpr (f y).1.property,in_window.mpr y.property,in_window.mpr (f y).2.property⟩
      ⟨in_window.mpr x.property,in_window.mpr y.property,in_window.mpr z.property⟩ (hf y) e
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  rw [he]
  simp only [ZeroAt,Set.ofPred_and]
  apply IsClosed.inter
  · refine isClosed_eq ?_ continuous_const
    unfold H FivePointMonotone.PhaseDiagram.Domain.h gaussian
    fun_prop
  · refine isClosed_eq ?_ continuous_const
    unfold G gap energyAt familyEnergy depthEnergy gaussian
    fun_prop

lemma curve :
    ∃ A L : ℝ → ℝ, ContinuousOn A (Icc (b-d) (b+d)) ∧
      ContinuousOn L (Icc (b-d) (b+d)) ∧ StrictMonoOn L (Icc (b-d) (b+d)) ∧
      ∀ y ∈ Icc (b-d) (b+d), Inside a b l u d v (A y) y (L y) ∧ ZeroAt (A y) y (L y) := by
  classical
  obtain ⟨f,hf,hz⟩ := h.continuous_pair
  let A (y : ℝ) : ℝ := if hy : y ∈ Icc (b-d) (b+d) then (f ⟨y,hy⟩).1 else 0
  let L (y : ℝ) : ℝ := if hy : y ∈ Icc (b-d) (b+d) then (f ⟨y,hy⟩).2 else 0
  have hA (y : Icc (b-d) (b+d)) : A y = (f y).1 := dite_eq_left y.property
  have hL (y : Icc (b-d) (b+d)) : L y = (f y).2 := dite_eq_left y.property
  have hr (y : ℝ) (hy : y ∈ Icc (b-d) (b+d)) :
      Inside a b l u d v (A y) y (L y) ∧ ZeroAt (A y) y (L y) := by
    rw [show A y = (f ⟨y,hy⟩).1 from hA ⟨y,hy⟩,show L y = (f ⟨y,hy⟩).2 from hL ⟨y,hy⟩]
    exact ⟨⟨in_window.mpr (f ⟨y,hy⟩).1.property,in_window.mpr hy,
      in_window.mpr (f ⟨y,hy⟩).2.property⟩,hz ⟨y,hy⟩⟩
  refine ⟨A,L,continuousOn_iff_continuous_domRestrict.mpr ?_,
    continuousOn_iff_continuous_domRestrict.mpr ?_,?_,hr⟩
  · exact (continuous_subtype_val.comp hf.fst).congr (fun y => (hA y).symm)
  · exact (continuous_subtype_val.comp hf.snd).congr (fun y => (hL y).symm)
  · intro y hy Y hY hlt
    exact h.increasing (hr y hy).1 (hr Y hY).1 (hr y hy).2 (hr Y hY).2 hlt

end Valid
end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
