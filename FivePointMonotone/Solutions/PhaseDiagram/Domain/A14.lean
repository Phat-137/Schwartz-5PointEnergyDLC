import FivePointMonotone.TaskStatements.PhaseDiagram.Domain

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone
open FivePointMonotone.PhaseDiagram
open FivePointMonotone.PhaseDiagram.Domain
open Set

private theorem critical_order {s l t m : ℝ}
    (h_sq : squareCritical s l) (h_diag : diagonalCritical t m) :
    0 < t ∧ t < s ∧ s < 1 / 2 := by
  rcases h_sq.1 with ⟨hs_lo, hs_hi⟩
  rcases h_diag.1 with ⟨ht_lo, ht_hi⟩
  refine ⟨by linarith, by linarith, by linarith⟩

private theorem unique_boundary_roots_of
    {t m : ℝ} {A L : ℝ → ℝ} {lT : ℝ}
    (h_diag : diagonalCritical t m)
    (h_bcurve : boundaryCurve t m A L lT)
    (h_sep : CurveSeparation t A L)
    (h_soft : SoftIndexTheory)
    (h_rad : RadialTheory) :
    uniqueBoundaryRoots t A L := by
  have ⟨h_int_soft, _, _⟩ := h_rad t m A L lT h_diag h_bcurve h_sep
  rcases h_bcurve with ⟨_, _, _, _, _, _, _, _, _, _, _, h_bc_pts⟩
  rcases h_soft with ⟨Lsoft, hLsoft, _⟩
  intro a b l
  constructor
  · rintro ⟨hcand, hroot⟩
    rcases hcand with ⟨ha_pos, hab, hab_sum, ha_lt_t, hz_lt⟩
    rcases hroot with ⟨hl_pos, hker_l, hgap_l⟩
    have hp_soft_dom : (a, b) ∈ softIndexDomain := ⟨ha_pos, hab, hab_sum⟩
    have hl_eq : l = Lsoft (a, b) :=
      ((hLsoft (a, b) hp_soft_dom).2.2.2.1 l hl_pos).1.mp hker_l
    have h_not_int : (a, b) ∉ interiorBand t A := by
      intro hmem
      obtain ⟨v, hv_pos, hv_ker, _, hv_gap, _⟩ := h_int_soft (a, b) hmem
      have hv_eq : v = Lsoft (a, b) :=
        ((hLsoft (a, b) hp_soft_dom).2.2.2.1 v hv_pos).1.mp hv_ker
      have hlv : l = v := hl_eq.trans hv_eq.symm
      rw [hlv] at hgap_l
      linarith
    have ht_lt_b : t < b := by
      by_contra h_not
      exact h_not_int ⟨ha_pos, hab, Or.inl (not_lt.mp h_not)⟩
    have hb_lt_half : b < 1 / 2 := by linarith
    have hb_ioo : b ∈ Ioo t (1 / 2) := ⟨ht_lt_b, hb_lt_half⟩
    have hAb_le_a : A b ≤ a := by
      by_contra h_not
      exact h_not_int ⟨ha_pos, hab, Or.inr ⟨ht_lt_b, hb_lt_half, lt_of_not_ge h_not⟩⟩
    have ha_le_Ab : a ≤ A b := by
      by_contra h_not
      have h_gt : A b < a := lt_of_not_ge h_not
      have hext : exteriorCandidate t (a, b) := ⟨ha_pos, hab, hb_lt_half, ha_lt_t, hz_lt⟩
      obtain ⟨beta, hbeta⟩ := (h_sep b hb_ioo).2 a h_gt hext
      have hpos := hbeta l hl_pos
      rw [hgap_l, hker_l] at hpos
      linarith
    have ha_eq : a = A b := le_antisymm ha_le_Ab hAb_le_a
    subst ha_eq
    have hAb_root := (h_bc_pts b hb_ioo).2
    have hL_eq : L b = Lsoft (A b, b) :=
      ((hLsoft (A b, b) hp_soft_dom).2.2.2.1 (L b) hAb_root.1).1.mp hAb_root.2.1
    exact ⟨hb_ioo, rfl, hl_eq.trans hL_eq.symm⟩
  · rintro ⟨hb_ioo, rfl, rfl⟩
    exact h_bc_pts b hb_ioo

private theorem realizable_eq_expected
    {s l t : ℝ} {A : ℝ → ℝ}
    (h_red : SphericalReduction)
    (h_large : LargeDiagonalExclusion s l)
    (h_coex : CoexistenceExclusion t A)
    (h_wit : DomainWitnesses s l t A) :
    realizable = expectedDomain s t A := by
  rcases h_wit with ⟨hend_real, _, hsq_real, _, hint_real⟩
  ext p
  constructor
  · intro hp_real
    rcases hp_real with ⟨hp_tri, V, hV, hp_glob⟩
    have h_red_V := (h_red V hV).1 p hp_tri
    have hp_min : isMinOn (pullbackPotential V) domain p := h_red_V.1.mp hp_glob
    have hp_shape : Main.BoundaryShapes p.1 p.2 := h_red_V.2 hp_min
    rcases hp_shape with ⟨hp1, hp2⟩ | ⟨hp1_pos, hp_eq, _⟩ | ⟨hp1_pos, hp_lt, _⟩
    · left
      left
      change p = (0, 1 / 2)
      ext
      · exact hp1
      · exact hp2
    · left
      right
      have hp_le_s : p.1 ≤ s := (h_large V hV p hp_min).1
      refine ⟨p.1, ⟨hp1_pos, hp_le_s⟩, ?_⟩
      change (p.1, p.1) = p
      ext
      · rfl
      · exact hp_eq
    · right
      have hp_ne_end : p ≠ endpoint := by
        intro h_eq
        have : p.1 = 0 := congrArg Prod.fst h_eq
        linarith
      exact h_coex p ⟨hp_tri, V, hV, hp_glob⟩ hp_lt hp_ne_end
  · intro hp_exp
    rcases hp_exp with (hp_end | hp_sq) | hp_int
    · rw [mem_singleton_iff.mp hp_end]
      exact hend_real
    · rcases hp_sq with ⟨x, hx, rfl⟩
      exact hsq_real x hx
    · exact (hint_real p hp_int).1

theorem a14 : a14Spec := by
  intro h_red h_uniq_sq h_uniq_diag s l t m A L lT h_sq h_diag h_bcurve h_sep h_large h_coex h_wit h_soft h_rad
  have ⟨ht_pos, ht_lt_s, hs_lt_half⟩ := critical_order h_sq h_diag
  have h_uniq_roots : uniqueBoundaryRoots t A L :=
    unique_boundary_roots_of h_diag h_bcurve h_sep h_soft h_rad
  have h_real_eq : realizable = expectedDomain s t A :=
    realizable_eq_expected h_red h_large h_coex h_wit
  rcases h_wit with ⟨_, h_both_end, _, h_one_gauss, h_int_wit⟩
  refine ⟨h_uniq_sq, h_uniq_diag, h_sq, h_diag, h_bcurve, h_uniq_roots, h_real_eq,
    fun p hp => (h_int_wit p hp).2, h_one_gauss, h_both_end, ?_, ?_⟩
  · intro V hV h_glob_s
    have hs_tri : triangle (square s) := by
      change 0 ≤ s ∧ s ≤ s ∧ s ≤ 1 / 2
      exact ⟨by linarith, le_rfl, by linarith⟩
    have hs_min : isMinOn (pullbackPotential V) domain (square s) :=
      ((h_red V hV).1 (square s) hs_tri).1.mp h_glob_s
    exact ((h_large V hV (square s) hs_min).2.1 rfl).2
  · rcases h_bcurve with ⟨_, _, _, _, _, _, _, _, _, _, _, h_bc_pts⟩
    have h_cl_sub : closure (realizable ∩ offDiagonal) ⊆ {q : Param | q.1 ≤ t} := by
      refine closure_minimal ?_ (isClosed_le continuous_fst continuous_const)
      rintro q ⟨hq_real, hq_off⟩
      rw [h_real_eq] at hq_real
      rcases hq_real with (hq_end | hq_sq) | hq_int
      · rw [mem_singleton_iff.mp hq_end]
        change (0 : ℝ) ≤ t
        linarith
      · rcases hq_sq with ⟨x, _, rfl⟩
        change x < x at hq_off
        exact False.elim (lt_irrefl x hq_off)
      · rcases hq_int with ⟨_, hq_lt, hq_le | ⟨hq2_gt, hq2_lt, hq1_lt_A⟩⟩
        · change q.1 ≤ t
          linarith
        · have hA_lt_t : A q.2 < t := (h_bc_pts q.2 ⟨hq2_gt, hq2_lt⟩).1.2.2.2.1
          change q.1 ≤ t
          linarith
    have h_approx : ∀ x ∈ Ioc 0 t, square x ∈ closure (realizable ∩ offDiagonal) := by
      rintro x ⟨hx_pos, hx_le_t⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ := min (x / 2) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ_le_x : δ ≤ x / 2 := min_le_left _ _
      have hδ_le_ε : δ ≤ ε / 2 := min_le_right _ _
      refine ⟨(x - δ, x), ⟨?_, ?_⟩, ?_⟩
      · rw [h_real_eq]
        right
        exact ⟨by linarith, by linarith, Or.inl hx_le_t⟩
      · change x - δ < x
        linarith
      · change dist (x, x) (x - δ, x) < ε
        rw [Prod.dist_eq, dist_self, Real.dist_eq]
        have hsub : x - (x - δ) = δ := by ring
        rw [hsub, abs_of_pos hδ_pos, max_eq_left (le_of_lt hδ_pos)]
        linarith
    ext p
    constructor
    · rintro ⟨⟨hp_real, ⟨x, rfl⟩⟩, hp_not_cl⟩
      rw [h_real_eq] at hp_real
      have hx_ioc : x ∈ Ioc 0 s := by
        rcases hp_real with (h_end | h_sq_mem) | h_int_mem
        · have h_eq : (x, x) = (0, (1 / 2 : ℝ)) := mem_singleton_iff.mp h_end
          have hx0 : x = 0 := congrArg Prod.fst h_eq
          have hx1 : x = 1 / 2 := congrArg Prod.snd h_eq
          linarith
        · rcases h_sq_mem with ⟨y, hy, hy_eq⟩
          have hyx : y = x := congrArg Prod.fst hy_eq
          rwa [← hyx]
        · have hxx : x < x := h_int_mem.2.1
          exact False.elim (lt_irrefl x hxx)
      have ht_lt_x : t < x := by
        by_contra h_not
        exact hp_not_cl (h_approx x ⟨hx_ioc.1, not_lt.mp h_not⟩)
      exact ⟨x, ⟨ht_lt_x, hx_ioc.2⟩, rfl⟩
    · rintro ⟨x, ⟨ht_lt_x, hx_le_s⟩, rfl⟩
      refine ⟨⟨?_, ⟨x, rfl⟩⟩, ?_⟩
      · rw [h_real_eq]
        left
        right
        exact ⟨x, ⟨by linarith, hx_le_s⟩, rfl⟩
      · intro h_mem_cl
        have hx_le_t : x ≤ t := h_cl_sub h_mem_cl
        linarith

end FivePointMonotone.Solutions.PhaseDiagram.Domain
