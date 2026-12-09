import FivePointMonotone.TaskStatements.PhaseDiagram.Phases
import FivePointMonotone.Solutions.Foundation.F1
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace FivePointMonotone.Solutions.PhaseDiagram.N

open FivePointMonotone.Foundation FivePointMonotone.Solutions.Foundation
open FivePointMonotone.PhaseDiagram.Phases
open Set
open scoped Topology

/-- An infinite level set on a compact subset would force the analytic function
to be constant even near the point where its derivative is nonzero. -/
private lemma finite_level_set {H : ℝ → ℝ} {K U : Set ℝ} {x : ℝ}
    (hK : IsCompact K) (hsub : K ⊆ U) (hU : IsPreconnected U) (hx : U ∈ 𝓝 x)
    (hH : AnalyticOnNhd ℝ H U) (hd : deriv H x ≠ 0) (m : ℝ) :
    {a ∈ K | H a = m}.Finite := by
  by_contra hinf
  obtain ⟨a, ha, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK (sep_subset _ _)
  have heq : EqOn H (fun _ => m) U :=
    hH.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hU (hsub ha)
      ((accPt_iff_frequently_nhdsNE.mp hacc).mono fun _ h => h.2)
  exact hd ((heq.eventuallyEq_of_mem hx).deriv_eq.trans (deriv_const x m))

/-- Every minimizing pair is on the coordinate graph, at the energy of any one minimizer. -/
private lemma finite_depth_minimizers {f : ℝ → ℝ} {s a₀ b₀ : ℝ} {B : ℝ → ℝ}
    (hc : CoordinateCurve f s B) (he : ExtendedCurve f s B)
    (h₀ : FamilyMinimizer f a₀ b₀) :
    {p : DepthPair | FamilyMinimizer f p.1 p.2}.Finite := by
  obtain ⟨lo, hi, B', hlo, hhi, heq, _, hH, hd⟩ := he
  have hneg : -(1 / 2 : ℝ) < 0 := by norm_num
  have hsub : Icc 0 s ⊆ Ioo lo hi := Icc_subset_Ioo (hlo.trans hneg) hhi
  have hx : -(1 / 2 : ℝ) ∈ Ioo lo hi := ⟨hlo, hneg.trans (hc.1.1.trans hhi)⟩
  have hfin := finite_level_set isCompact_Icc hsub isPreconnected_Ioo
    (isOpen_Ioo.mem_nhds hx) hH hd.ne (depthEnergy f a₀ b₀)
  apply (hfin.image (fun a => (a, B a))).subset
  rintro ⟨a, b⟩ (hp : FamilyMinimizer f a b)
  obtain ⟨ha, rfl, _⟩ := (hc.2.2.2.2 a b).mp hp
  refine ⟨a, ⟨ha, ?_⟩, rfl⟩
  rw [heq ha]
  exact le_antisymm (hp.2 _ _ h₀.1) (h₀.2 _ _ hp.1)

theorem n05 : n05Spec := by
  intro classified h01 h02 h03 h04 V hV
  obtain ⟨⟨a₀, b₀, h₀⟩, hshape, hclass⟩ := classified V hV
  have hf := h02 V hV
  obtain ⟨s, B, hc⟩ := h03 _ hf
  have he := h04 _ s B hf hc
  let S := {p : DepthPair | FamilyMinimizer (pullbackPotential V) p.1 p.2}
  let : Finite S := (finite_depth_minimizers hc he h₀).to_subtype
  obtain ⟨_ | n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  · exact Fin.elim0 (e ⟨(a₀, b₀), h₀⟩)
  let p (i : Fin (n + 1)) : DepthPair := (e.symm i).val
  have hp (i : Fin (n + 1)) : FamilyMinimizer (pullbackPotential V) (p i).1 (p i).2 :=
    (e.symm i).property
  refine ⟨n, fun i => depthConfig (p i).1 (p i).2, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨ha, hab, hb⟩ := (hp i).1
    have hb₁ : (p i).2 < 1 := hb.trans_lt (by norm_num)
    have hv := f1.depthValid _ _ ((abs_of_nonneg ha).trans_lt (hab.trans_lt hb₁))
      ((abs_of_nonneg (ha.trans hab)).trans_lt hb₁)
    refine (hclass _ hv).mpr ⟨_, _, hp i, ?_⟩
    exact ⟨1, Equiv.refl _, by simp, by simp⟩
  · intro i j hcong
    obtain ⟨ha, hb⟩ := h01 _ _ _ _ (hshape _ _ (hp i)) (hshape _ _ (hp j)) hcong
    exact e.symm.injective (Subtype.ext (Prod.ext ha hb))
  · intro Y hY
    obtain ⟨a, b, hab, hcong⟩ := (hclass Y hY.1).mp hY
    refine ⟨e ⟨(a, b), hab⟩, ?_⟩
    simpa only [p, Equiv.symm_apply_apply] using hcong

end FivePointMonotone.Solutions.PhaseDiagram.N
