import FivePointMonotone.TaskStatements.PhaseDiagram.Phases
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace FivePointMonotone.Solutions.PhaseDiagram.N

open FivePointMonotone.Foundation FivePointMonotone.PhaseDiagram.Phases Set

noncomputable section

private abbrev box := Icc (0 : ℝ) (1 / 2)

variable {f : ℝ → ℝ} {a b s : ℝ}

private lemma neg_lt_one (ha : a ∈ box) : -a < 1 :=
  (neg_nonpos.mpr ha.1).trans_lt zero_lt_one

private lemma prod_lt_one (ha : a ∈ box) (hb : b ∈ box) : a * b < 1 :=
  (mul_le_mul ha.2 hb.2 hb.1 (by norm_num)).trans_lt (by norm_num)

private lemma quad_lt_one (ha : a ∈ box) : 2 * a ^ 2 - 1 < 1 := by
  rw [sq]
  linarith only [prod_lt_one ha ha]

/-- The energy derivative with respect to the second depth. -/
private def G (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  -2 * deriv f (-b) + 4 * (a * deriv f (a * b)) + 4 * (b * deriv f (2 * b ^ 2 - 1))

private lemma deriv_mono (hf : AnalyticPotential f) : StrictMonoOn (deriv f) (Iio 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Iio _) hf.1.deriv.continuousOn ?_
  exact fun t ht => (hf.2 t (interior_subset ht)).2.1

private lemma G_left (hf : AnalyticPotential f) (hb : b ∈ box) :
    StrictMonoOn (fun a => G f a b) box := by
  intro x hx y hy hxy
  have h₁ := mul_lt_mul_of_pos_right hxy (hf.2 _ (prod_lt_one hx hb)).1
  have h₂ := (deriv_mono hf).monotoneOn (prod_lt_one hx hb) (prod_lt_one hy hb)
    (mul_le_mul_of_nonneg_right hxy.le hb.1)
  have h := h₁.trans_le (mul_le_mul_of_nonneg_left h₂ hy.1)
  exact add_lt_add_of_lt_of_le
    (add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left h (by norm_num))) le_rfl

private lemma G_right (hf : AnalyticPotential f) (ha : a ∈ box) :
    StrictMonoOn (G f a) box := by
  intro x hx y hy hxy
  have hg := deriv_mono hf
  have h₁ := hg (neg_lt_one hy) (neg_lt_one hx) (neg_lt_neg hxy)
  have h₂ := mul_le_mul_of_nonneg_left (hg.monotoneOn (prod_lt_one ha hx)
    (prod_lt_one ha hy) (mul_le_mul_of_nonneg_left hxy.le ha.1)) ha.1
  have hq : 2 * x ^ 2 - 1 ≤ 2 * y ^ 2 - 1 := by
    rw [sq, sq]
    linarith only [mul_self_le_mul_self hx.1 hxy.le]
  have h₃ := mul_le_mul hxy.le (hg.monotoneOn (quad_lt_one hx) (quad_lt_one hy) hq)
    (hf.2 _ (quad_lt_one hx)).1.le hy.1
  exact add_lt_add_of_lt_of_le
    (add_lt_add_of_lt_of_le (mul_lt_mul_of_neg_left h₁ (by norm_num))
      (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
    (mul_le_mul_of_nonneg_left h₃ (by norm_num))

private lemma G_diag (hf : AnalyticPotential f) : StrictMonoOn (fun t => G f t t) box := by
  intro x hx y hy hxy
  exact ((G_left hf hx) hx hy hxy).trans ((G_right hf hy) hx hy hxy)

private lemma G_cont (hf : AnalyticPotential f) {A : ℝ → ℝ}
    (hA : ContinuousAt A b) (ha : A b ∈ box) (hb : b ∈ box) :
    ContinuousAt (fun t => G f (A t) t) b := by
  have comp {u : ℝ → ℝ} (hu : ContinuousAt u b) (h : u b < 1) :
      ContinuousAt (fun t => deriv f (u t)) b :=
    (hf.1.deriv (u b) h).continuousAt.comp hu
  have h₁ := comp (u := fun t => -t) (by fun_prop) (neg_lt_one hb)
  have h₂ := comp (u := fun t => A t * t) (by fun_prop) (prod_lt_one ha hb)
  have h₃ := comp (u := fun t => 2 * t ^ 2 - 1) (by fun_prop) (quad_lt_one hb)
  unfold G
  fun_prop

/-- The two paths needed below have first coordinate constant or equal to the second. -/
private lemma energy_deriv (hf : AnalyticPotential f) {A : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt A d b) (ha : A b ∈ box) (hb : b ∈ box) :
    HasDerivAt (fun t => depthEnergy f (A t) t) (d * G f b (A b) + G f (A b) b) b := by
  have comp {u : ℝ → ℝ} {v : ℝ} (hu : HasDerivAt u v b) (h : u b < 1) :
      HasDerivAt (fun t => f (u t)) (deriv f (u b) * v) b :=
    (hf.1 _ h).differentiableAt.hasDerivAt.comp b hu
  have hi := hasDerivAt_id' b
  have h₁ := (comp hd.fun_neg (neg_lt_one ha)).const_mul 2
  have h₂ := (comp hi.fun_neg (neg_lt_one hb)).const_mul 2
  have h₃ := (comp (hd.mul hi) (prod_lt_one ha hb)).const_mul 4
  have h₄ := comp (((hd.pow 2).const_mul 2).sub_const 1) (quad_lt_one ha)
  have h₅ := comp (((hi.pow 2).const_mul 2).sub_const 1) (quad_lt_one hb)
  refine ((((h₁.fun_add h₂).fun_add h₃).fun_add h₄).fun_add h₅).congr_deriv ?_
  simp only [G, Pi.mul_apply, Pi.pow_apply]
  rw [mul_comm b (A b)]
  ring

private lemma vertical_deriv (hf : AnalyticPotential f) (ha : a ∈ box) (hb : b ∈ box) :
    HasDerivAt (depthEnergy f a) (G f a b) b := by
  simpa only [zero_mul, zero_add] using energy_deriv hf (hasDerivAt_const b a) ha hb

private lemma diagonal_deriv (hf : AnalyticPotential f) (hb : b ∈ box) :
    HasDerivAt (fun t => depthEnergy f t t) (2 * G f b b) b := by
  simpa only [one_mul, two_mul] using energy_deriv hf (hasDerivAt_id' b) hb hb

private lemma zero_mem : (0 : ℝ) ∈ box := ⟨le_rfl, by norm_num⟩

private lemma half_mem : (1 / 2 : ℝ) ∈ box := ⟨by norm_num, le_rfl⟩

/-- Comparing with this corner supplies both endpoint signs on the diagonal
and the upper endpoint sign on every vertical section. -/
private lemma G_corner (f : ℝ → ℝ) : G f 0 (1 / 2) = 0 := by
  unfold G
  rw [show 2 * (1 / 2 : ℝ) ^ 2 - 1 = -(1 / 2) by norm_num]
  ring

private lemma diagonal_root (hf : AnalyticPotential f) :
    ∃ s ∈ Ioo (0 : ℝ) (1 / 2), G f s s = 0 := by
  have hc : ContinuousOn (fun t => G f t t) box :=
    fun _ ht => (G_cont hf (A := id) continuousAt_id ht ht).continuousWithinAt
  have h : (0 : ℝ) < 1 / 2 := by norm_num
  refine intermediate_value_Ioo h.le hc ?_
  exact ⟨((G_right hf zero_mem) zero_mem half_mem h).trans_eq (G_corner f),
    (G_corner f).symm.trans_lt ((G_left hf half_mem) zero_mem half_mem h)⟩

private lemma coordinate_roots (hf : AnalyticPotential f) (hs : s ∈ box) (hz : G f s s = 0) :
    ∃ B : ℝ → ℝ, ∀ a ∈ Icc 0 s, B a ∈ Icc a (1 / 2) ∧ G f a (B a) = 0 := by
  have roots : ∀ a ∈ Icc 0 s, ∃ b ∈ Icc a (1 / 2), G f a b = 0 := by
    intro a has
    have ha : a ∈ box := ⟨has.1, has.2.trans hs.2⟩
    have hc : ContinuousOn (G f a) (Icc a (1 / 2)) :=
      fun _ ht => (G_cont hf (A := fun _ => a) continuousAt_const ha
        (Icc_subset_Icc_left ha.1 ht)).continuousWithinAt
    exact intermediate_value_Icc ha.2 hc
      ⟨((G_diag hf).monotoneOn ha hs has.2).trans_eq hz,
        (G_corner f).symm.trans_le ((G_left hf half_mem).monotoneOn zero_mem ha ha.1)⟩
  choose! B hB hG using roots
  exact ⟨B, fun a ha => ⟨hB a ha, hG a ha⟩⟩

/-- On either side of a stationary point, the energy is strictly larger.
The same comparison to the right works at a point of positive derivative. -/
private lemma value_lt {P D : ℝ → ℝ}
    (hd : ∀ x ∈ box, HasDerivAt P (D x) x) (hm : StrictMonoOn D box)
    (ha : a ∈ box) (hb : b ∈ box) (hne : a ≠ b) (hsign : 0 ≤ D a * (b - a)) :
    P a < P b := by
  have secant {x y : ℝ} (hx : x ∈ box) (hy : y ∈ box) (h : x < y) :
      D x * (y - x) < P y - P x ∧ P y - P x < D y * (y - x) := by
    have sub : Icc x y ⊆ box := Icc_subset_Icc hx.1 hy.2
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope P D h
      (fun t ht => (hd t (sub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hd t (sub (Ioo_subset_Icc_self ht)))
    have hmem := sub (Ioo_subset_Icc_self hc)
    rw [← (eq_div_iff (sub_pos.mpr h).ne').mp heq]
    exact ⟨mul_lt_mul_of_pos_right (hm hx hmem hc.1) (sub_pos.mpr h),
      mul_lt_mul_of_pos_right (hm hmem hy hc.2) (sub_pos.mpr h)⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact sub_pos.mp (hsign.trans_lt (secant ha hb h).1)
  · linarith only [hsign, (secant hb ha h).2]

/-- For `s < a ≤ b`, first move along the diagonal to `(a, a)`, then increase
the second depth. The first step increases the energy strictly. -/
private lemma above_diagonal_root (hf : AnalyticPotential f) (hs : s ∈ box)
    (hz : G f s s = 0) (hab : DepthDomain a b) (hsa : s < a) :
    depthEnergy f s s < depthEnergy f a b := by
  have ha : a ∈ box := ⟨hab.1, hab.2.1.trans hab.2.2⟩
  have hb : b ∈ box := ⟨hab.1.trans hab.2.1, hab.2.2⟩
  have hm : StrictMonoOn (fun x => 2 * G f x x) box :=
    fun _ hx _ hy hxy => mul_lt_mul_of_pos_left (G_diag hf hx hy hxy) (by norm_num)
  have hdiag : depthEnergy f s s < depthEnergy f a a :=
    value_lt (fun _ ht => diagonal_deriv hf ht) hm hs ha hsa.ne (by simp [hz])
  rcases hab.2.1.eq_or_lt with rfl | hlt
  · exact hdiag
  have hpos : 0 < G f a a := hz.symm.trans_lt (G_diag hf hs ha hsa)
  exact hdiag.trans (value_lt (fun _ ht => vertical_deriv hf ha ht) (G_right hf ha)
    ha hb hlt.ne (mul_nonneg hpos.le (sub_nonneg.mpr hlt.le)))

theorem n03 : n03Spec := by
  intro f hf
  obtain ⟨s, hs, hz⟩ := diagonal_root hf
  have hs' : s ∈ box := Ioo_subset_Icc_self hs
  obtain ⟨B, hB⟩ := coordinate_roots hf hs' hz
  have sub : Icc 0 s ⊆ box := Icc_subset_Icc_right hs'.2
  have hmem {a : ℝ} (ha : a ∈ Icc 0 s) : B a ∈ box :=
    Icc_subset_Icc_left ha.1 (hB a ha).1
  have hdomain {a : ℝ} (ha : a ∈ Icc 0 s) : DepthDomain a (B a) :=
    ⟨ha.1, (hB a ha).1⟩
  have uniq {a b : ℝ} (ha : a ∈ Icc 0 s) (hb : b ∈ box) :
      G f a b = 0 ↔ b = B a := by
    rw [← (hB a ha).2]
    exact (G_right hf (sub ha)).eq_iff_eq hb (hmem ha)
  have hmin {a b : ℝ} (ha : a ∈ Icc 0 s) (hb : b ∈ box) (hne : b ≠ B a) :
      depthEnergy f a (B a) < depthEnergy f a b :=
    value_lt (fun _ ht => vertical_deriv hf (sub ha) ht) (G_right hf (sub ha))
      (hmem ha) hb hne.symm (by simp [(hB a ha).2])
  refine ⟨s, B, hs, ?_, ?_, ?_, ?_⟩
  · intro z hz'
    rw [(diagonal_deriv hf hz').deriv, mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0),
      ← hz]
    exact (G_diag hf).eq_iff_eq hz' hs'
  · intro a ha
    refine ⟨(hB a ha).1, ?_⟩
    intro b hb
    change deriv (depthEnergy f a) b = 0 ↔ _
    rw [(vertical_deriv hf (sub ha) hb).deriv]
    exact uniq ha hb
  · intro x hx y hy hxy
    apply ((G_right hf (sub hy)).lt_iff_lt (hmem hy) (hmem hx)).mp
    rw [(hB y hy).2, ← (hB x hx).2]
    exact G_left hf (hmem hx) (sub hx) (sub hy) hxy
  · intro a b
    constructor
    · intro h
      have ha : a ∈ Icc 0 s := by
        refine ⟨h.1.1, le_of_not_gt fun hsa => ?_⟩
        exact (above_diagonal_root hf hs' hz h.1 hsa).not_ge (h.2 s s ⟨hs'.1, le_rfl, hs'.2⟩)
      have hb : b ∈ box := ⟨h.1.1.trans h.1.2.1, h.1.2.2⟩
      have heq : b = B a := by
        by_contra hne
        exact (hmin ha hb hne).not_ge (h.2 a (B a) (hdomain ha))
      subst b
      exact ⟨ha, rfl, fun t ht => h.2 t (B t) (hdomain ht)⟩
    · rintro ⟨ha, rfl, h⟩
      refine ⟨hdomain ha, ?_⟩
      intro x y hxy
      rcases le_or_gt x s with hxs | hsx
      · have hx : x ∈ Icc 0 s := ⟨hxy.1, hxs⟩
        apply (h x hx).trans
        by_cases heq : y = B x
        · exact heq ▸ le_rfl
        · exact (hmin hx ⟨hxy.1.trans hxy.2.1, hxy.2.2⟩ heq).le
      · have hss : s ∈ Icc 0 s := ⟨hs'.1, le_rfl⟩
        have hBs : s = B s := (uniq hss hs').mp hz
        have hle := h s hss
        rw [← hBs] at hle
        exact hle.trans (above_diagonal_root hf hs' hz hxy hsx).le

end

end FivePointMonotone.Solutions.PhaseDiagram.N
