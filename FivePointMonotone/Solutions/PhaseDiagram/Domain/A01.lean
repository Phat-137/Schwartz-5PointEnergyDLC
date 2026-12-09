import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.Tactic.Linarith

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone
open FivePointMonotone.PhaseDiagram
open FivePointMonotone.PhaseDiagram.Domain

private theorem congruent_refl (X : Config) : Congruent X X := by
  refine ⟨1, Equiv.refl (Fin 5), ?_, ?_⟩
  · simp
  · intro i
    simp

private theorem abs_lt_one_of_depthDomain {a b : ℝ} (h : DepthDomain a b) :
    |a| < 1 ∧ |b| < 1 := by
  rcases h with ⟨ha, hab, hb⟩
  constructor <;> (rw [abs_lt]; constructor <;> linarith)

private theorem abs_le_one_of_depthDomain {a b : ℝ} (h : DepthDomain a b) :
    |a| ≤ 1 ∧ |b| ≤ 1 := by
  have ⟨ha, hb⟩ := abs_lt_one_of_depthDomain h
  exact ⟨le_of_lt ha, le_of_lt hb⟩

private theorem isMinOn_domain_iff_depthMinimizer (f : ℝ → ℝ) (p : Param) :
    isMinOn f domain p ↔ Main.DepthMinimizer f p.1 p.2 := by
  constructor
  · rintro ⟨hp, hle⟩
    exact ⟨hp, fun x y hxy => hle (x, y) hxy⟩
  · rintro ⟨hp, hle⟩
    exact ⟨hp, fun q hq => hle q.1 q.2 hq⟩

theorem a01 : a01Spec := by
  intro h_m2 h_f1 h_id
  refine ⟨?_, h_id⟩
  intro V hV
  rcases h_m2 V hV with ⟨_, h_shapes, h_min⟩
  refine ⟨?_, ?_⟩
  · intro p hp
    refine ⟨?_, ?_⟩
    · rw [isMinOn_domain_iff_depthMinimizer]
      have ⟨ha_lt, hb_lt⟩ := abs_lt_one_of_depthDomain hp
      have ⟨ha_le, hb_le⟩ := abs_le_one_of_depthDomain hp
      have h_valid_p : Valid (depthConfig p.1 p.2) := h_f1.depthValid p.1 p.2 ha_lt hb_lt
      have h_energy_p : energy (pullbackPotential V) (depthConfig p.1 p.2) =
          Foundation.depthEnergy (pullbackPotential V) p.1 p.2 :=
        h_f1.depthEnergy_eq (pullbackPotential V) p.1 p.2 ha_le hb_le
      constructor
      · intro h_glob
        refine ⟨hp, ?_⟩
        intro x y hxy
        have ⟨hx_lt, hy_lt⟩ := abs_lt_one_of_depthDomain hxy
        have ⟨hx_le, hy_le⟩ := abs_le_one_of_depthDomain hxy
        have h_valid_xy : Valid (depthConfig x y) := h_f1.depthValid x y hx_lt hy_lt
        have h_energy_xy : energy (pullbackPotential V) (depthConfig x y) =
            Foundation.depthEnergy (pullbackPotential V) x y :=
          h_f1.depthEnergy_eq (pullbackPotential V) x y hx_le hy_le
        rw [← h_energy_p, ← h_energy_xy]
        exact h_glob.2 (depthConfig x y) h_valid_xy
      · intro h_fam
        exact (h_min (depthConfig p.1 p.2) h_valid_p).mpr
          ⟨p.1, p.2, h_fam, congruent_refl (depthConfig p.1 p.2)⟩
    · intro h_dom_min
      exact h_shapes p.1 p.2 ((isMinOn_domain_iff_depthMinimizer _ p).mp h_dom_min)
  · intro X hX_valid hX_min
    obtain ⟨a, b, h_fam, h_cong⟩ := (h_min X hX_valid).mp hX_min
    exact ⟨(a, b), (isMinOn_domain_iff_depthMinimizer _ (a, b)).mpr h_fam, h_cong⟩

end FivePointMonotone.Solutions.PhaseDiagram.Domain
