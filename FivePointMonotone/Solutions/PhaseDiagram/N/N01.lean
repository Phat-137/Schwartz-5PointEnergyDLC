import FivePointMonotone.TaskStatements.PhaseDiagram.Phases
import FivePointMonotone.Solutions.Foundation.F7

namespace FivePointMonotone.Solutions.PhaseDiagram.N

open FivePointMonotone

private theorem depth_ip_values {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1/2) {i j : Fin 5} (hij : i ≠ j) :
    let v := ip (depthConfig a b) i j
    v = -a ∨ v = -b ∨ v = a*b ∨ v = 2*a^2-1 ∨ v = 2*b^2-1 := by
  have sq (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1/2) : 0 ≤ 1-u^2 := by
    nlinarith [mul_nonneg h0 (show 0 ≤ 1-u by linarith)]
  have sa := Real.sq_sqrt (sq a ha (hab.trans hb))
  have sb := Real.sq_sqrt (sq b (ha.trans hab) hb)
  fin_cases i <;> fin_cases j <;> norm_num [ip, dot, depthConfig, Fin.sum_univ_succ] at hij <;> norm_num [ip, dot, depthConfig, Fin.sum_univ_succ] <;>
    first | (left; ring; done) | (right; left; ring; done) | (right; right; left; ring; done) |
      (right; right; right; left; nlinarith only [sa]) |
      (right; right; right; right; nlinarith only [sb])

private theorem ip_near_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1/2) {i j : Fin 5} (hij : i ≠ j)
    (hl : -(1/2 : ℝ) < ip (depthConfig a b) i j)
    (hu : ip (depthConfig a b) i j < 0) :
    ip (depthConfig a b) i j = -a ∨ ip (depthConfig a b) i j = -b := by
  have square_bound (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1/2) : u^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/2-u by linarith) (show 0 ≤ 1/2+u by linarith)]
  rcases depth_ip_values ha hab hb hij with h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · linarith [mul_nonneg ha (ha.trans hab)]
  · linarith [square_bound a ha (hab.trans hb)]
  · linarith [square_bound b (ha.trans hab) hb]

private theorem positive_depth_not_tbp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ Congruent (depthConfig a b) (depthConfig 0 (1/2)) := by
  intro h
  obtain ⟨π, hπ⟩ := (Foundation.f7.congruent_iff _ _).mp h
  have he : ip (depthConfig a b) 1 3 = a*b := by
    norm_num [ip, dot, depthConfig, Fin.sum_univ_succ]
  have hval := depth_ip_values (a := 0) (b := 1/2) (by norm_num) (by norm_num)
    le_rfl (π.injective.ne (by decide : (1 : Fin 5) ≠ 3))
  rw [← hπ, he] at hval
  rcases hval with hh|hh|hh|hh|hh <;> nlinarith [mul_pos ha hb]

private theorem transverse_depth_order {a b c d : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : b < 1/2) (hc : 0 < c) (hcd : c ≤ d) (hd : d < 1/2)
    (h : Congruent (depthConfig a b) (depthConfig c d)) : c ≤ a ∧ b ≤ d := by
  obtain ⟨π, hπ⟩ := (Foundation.f7.congruent_iff _ _).mp h
  have ha' : ip (depthConfig a b) 0 1 = -a := by
    norm_num [ip, dot, depthConfig, Fin.sum_univ_succ]
  have hb' : ip (depthConfig a b) 0 3 = -b := by
    norm_num [ip, dot, depthConfig, Fin.sum_univ_succ]
  have ha'' := ip_near_zero hc.le hcd hd.le
    (π.injective.ne (by decide : (0 : Fin 5) ≠ 1))
    (show -(1/2 : ℝ) < ip (depthConfig c d) (π 0) (π 1) by
      rw [← hπ, ha']; linarith)
    (by rw [← hπ, ha']; linarith)
  have hb'' := ip_near_zero hc.le hcd hd.le
    (π.injective.ne (by decide : (0 : Fin 5) ≠ 3))
    (show -(1/2 : ℝ) < ip (depthConfig c d) (π 0) (π 3) by
      rw [← hπ, hb']; linarith)
    (by rw [← hπ, hb']; linarith)
  rw [← hπ, ha'] at ha''
  rw [← hπ, hb'] at hb''
  exact ⟨ha''.elim (by intro hh; linarith) (by intro hh; linarith),
    hb''.elim (by intro hh; linarith) (by intro hh; linarith)⟩

private theorem depth_positive {a b : ℝ} (h : Main.BoundaryShapes a b) :
    (a = 0 ∧ b = 1/2) ∨ (0 < a ∧ a ≤ b ∧ b < 1/2) := by
  rcases h with h|⟨ha, hab, hb⟩|⟨ha, hab, hb⟩
  · exact Or.inl h
  · exact Or.inr ⟨ha, hab.le, hb⟩
  · exact Or.inr ⟨ha, hab.le, hb⟩

theorem n01 : FivePointMonotone.PhaseDiagram.Phases.n01Spec := by
  intro a b c d h₁ h₂ h
  have hs : Congruent (depthConfig c d) (depthConfig a b) :=
    by
      obtain ⟨π, hπ⟩ := (Foundation.f7.congruent_iff _ _).mp h
      apply (Foundation.f7.congruent_iff _ _).mpr
      refine ⟨π.symm, fun i j => ?_⟩
      simpa using (hπ (π.symm i) (π.symm j)).symm
  rcases depth_positive h₁ with ⟨rfl, rfl⟩|⟨ha, hab, hb⟩ <;>
    rcases depth_positive h₂ with ⟨rfl, rfl⟩|⟨hc, hcd, hd⟩
  · exact ⟨rfl, rfl⟩
  · exact (positive_depth_not_tbp hc (hc.trans_le hcd) hs).elim
  · exact (positive_depth_not_tbp ha (ha.trans_le hab) h).elim
  · obtain ⟨hca, hbd⟩ := transverse_depth_order ha hab hb hc hcd hd h
    obtain ⟨hac, hdb⟩ := transverse_depth_order hc hcd hd ha hab hb hs
    exact ⟨hac.antisymm hca, hbd.antisymm hdb⟩

end FivePointMonotone.Solutions.PhaseDiagram.N
