import FivePointMonotone.TaskStatements.PhaseDiagram.Phases
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Convex.Deriv

namespace FivePointMonotone.Solutions.PhaseDiagram.N

open FivePointMonotone.Foundation FivePointMonotone.PhaseDiagram.Phases Set Filter Topology

open scoped ContDiff

noncomputable section

/-- The scalar analytic implicit function theorem at a simple root. -/
private lemma analytic_implicit {F : ℝ × ℝ → ℝ} {a b d : ℝ}
    (hF : AnalyticAt ℝ F (a, b)) (hz : F (a, b) = 0)
    (hd : HasDerivAt (fun y => F (a, y)) d b) (hne : d ≠ 0) :
    ∃ ψ : ℝ → ℝ, ψ a = b ∧ AnalyticAt ℝ ψ a ∧ ∀ᶠ x in 𝓝 a, F (x, ψ x) = 0 := by
  have hc : ContDiffAt ℝ ω F (a, b) := hF.contDiffAt
  have hw : (ω : ℕ∞ω) ≠ 0 := by simp
  have hpartial : fderiv ℝ F (a, b) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      ContinuousLinearMap.toSpanSingleton ℝ d :=
    ((hc.differentiableAt hw).hasFDerivAt.comp b
      (hasFDerivAt_prodMk_right a b)).unique hd.hasFDerivAt
  have hi : (fderiv ℝ F (a, b) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hpartial]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := ContinuousLinearMap.toSpanSingleton ℝ d⁻¹)
    · ext
      simp [ContinuousLinearMap.toSpanSingleton_apply, hne]
    · ext
      simp [ContinuousLinearMap.toSpanSingleton_apply, hne]
  refine ⟨hc.implicitFunction hw hi, hc.implicitFunction_apply_self hw hi,
    (hc.contDiffAt_implicitFunction hw hi).analyticAt, ?_⟩
  exact (hc.eventually_apply_implicitFunction hw hi).mono fun _ hx => hx.trans hz

variable {f B : ℝ → ℝ} {a b s : ℝ}

private abbrev unitI := Ioo (-1 : ℝ) 1

private lemma neg_lt_one (ha : a ∈ unitI) : -a < 1 := by linarith only [ha.1]

private lemma prod_lt_one (ha : a ∈ unitI) (hb : b ∈ unitI) : a * b < 1 := by
  apply lt_of_abs_lt
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_lt.mpr hb).le).trans_lt (abs_lt.mpr ha)

private lemma quad_lt_one (ha : a ∈ unitI) : 2 * a ^ 2 - 1 < 1 := by
  rw [sq]
  linarith only [prod_lt_one ha ha]

/-- The vertical derivative of the two-depth energy. -/
private def G (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  -2 * deriv f (-b) + 4 * (a * deriv f (a * b)) + 4 * (b * deriv f (2 * b ^ 2 - 1))

private lemma G_analytic (hf : AnalyticPotential f) (ha : a ∈ unitI) (hb : b ∈ unitI) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => G f p.1 p.2) (a, b) := by
  have comp {u : ℝ × ℝ → ℝ} (hu : AnalyticAt ℝ u (a, b)) (h : u (a, b) < 1) :
      AnalyticAt ℝ (fun p => deriv f (u p)) (a, b) := (hf.1.deriv _ h).fun_comp hu
  have hx : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) (a, b) := analyticAt_fst
  have hy : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) (a, b) := analyticAt_snd
  have c (r : ℝ) : AnalyticAt ℝ (fun _ : ℝ × ℝ => r) (a, b) := analyticAt_const
  have h₁ := comp (u := fun p => -p.2) hy.neg (neg_lt_one hb)
  have h₂ := comp (u := fun p => p.1 * p.2) (hx.mul hy) (prod_lt_one ha hb)
  have h₃ := comp (u := fun p => 2 * p.2 ^ 2 - 1)
    (((c 2).mul (hy.pow 2)).sub (c 1)) (quad_lt_one hb)
  exact (((c (-2)).mul h₁).add ((c 4).mul (hx.mul h₂))).add ((c 4).mul (hy.mul h₃))

/-- The vertical derivative is strictly increasing, also for negative first depth. -/
private lemma G_deriv (hf : AnalyticPotential f) (ha : a ∈ unitI) (hb : b ∈ unitI) :
    ∃ d, HasDerivAt (G f a) d b ∧ 0 < d := by
  have comp {u : ℝ → ℝ} {v : ℝ} (hu : HasDerivAt u v b) (h : u b < 1) :
      HasDerivAt (fun t => deriv f (u t)) (deriv (deriv f) (u b) * v) b :=
    (hf.1.deriv _ h).differentiableAt.hasDerivAt.comp b hu
  have hi := hasDerivAt_id' b
  have h₁ := (comp hi.fun_neg (neg_lt_one hb)).const_mul (-2)
  have h₂ := ((comp (hi.const_mul a) (prod_lt_one ha hb)).const_mul a).const_mul 4
  have h₃ := (hi.fun_mul (comp (((hi.pow 2).const_mul 2).sub_const 1)
    (quad_lt_one hb))).const_mul 4
  refine ⟨2 * deriv (deriv f) (-b) + 4 * a ^ 2 * deriv (deriv f) (a * b) +
    4 * deriv f (2 * b ^ 2 - 1) + 16 * b ^ 2 * deriv (deriv f) (2 * b ^ 2 - 1),
    ((h₁.fun_add h₂).fun_add h₃).congr_deriv ?_, ?_⟩
  · simp only [Pi.pow_apply]
    ring
  · have h₄ := (hf.2 _ (neg_lt_one hb)).2.1
    have h₅ := (hf.2 _ (prod_lt_one ha hb)).2.1
    have h₆ := (hf.2 _ (quad_lt_one hb)).1
    have h₇ := (hf.2 _ (quad_lt_one hb)).2.1
    positivity

private lemma G_cont (hf : AnalyticPotential f) (ha : a ∈ unitI) :
    ContinuousOn (G f a) unitI :=
  fun _ hb => (G_deriv hf ha hb).choose_spec.1.continuousAt.continuousWithinAt

private lemma G_mono (hf : AnalyticPotential f) (ha : a ∈ unitI) :
    StrictMonoOn (G f a) unitI := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (G_cont hf ha) ?_
  intro b hb
  obtain ⟨d, hd, hp⟩ := G_deriv hf ha (interior_subset hb)
  exact hp.trans_eq hd.deriv.symm

private lemma energy_analytic (hf : AnalyticPotential f) (ha : a ∈ unitI)
    (hb : B a ∈ unitI) (hB : AnalyticAt ℝ B a) :
    AnalyticAt ℝ (fun x => depthEnergy f x (B x)) a := by
  have comp {u : ℝ → ℝ} (hu : AnalyticAt ℝ u a) (h : u a < 1) :
      AnalyticAt ℝ (fun x => f (u x)) a := (hf.1 _ h).fun_comp hu
  have h₁ := comp (u := fun x => -x) (by fun_prop) (neg_lt_one ha)
  have h₂ := comp (u := fun x => -B x) (by fun_prop) (neg_lt_one hb)
  have h₃ := comp (u := fun x => x * B x) (by fun_prop) (prod_lt_one ha hb)
  have h₄ := comp (u := fun x => 2 * x ^ 2 - 1) (by fun_prop) (quad_lt_one ha)
  have h₅ := comp (u := fun x => 2 * B x ^ 2 - 1) (by fun_prop) (quad_lt_one hb)
  have c (r : ℝ) : AnalyticAt ℝ (fun _ : ℝ => r) a := analyticAt_const
  exact (((((c 2).mul h₁).add ((c 2).mul h₂)).add ((c 4).mul h₃)).add h₄).add h₅

/-- Chain rule along a path, including a vertical line and the implicit graph. -/
private lemma energy_deriv (hf : AnalyticPotential f) {A : ℝ → ℝ} {u v : ℝ}
    (hu : HasDerivAt A u a) (hv : HasDerivAt B v a) (ha : A a ∈ unitI) (hb : B a ∈ unitI) :
    HasDerivAt (fun x => depthEnergy f (A x) (B x))
      (u * G f (B a) (A a) + v * G f (A a) (B a)) a := by
  have comp {w : ℝ → ℝ} {d : ℝ} (hw : HasDerivAt w d a) (h : w a < 1) :
      HasDerivAt (fun x => f (w x)) (deriv f (w a) * d) a :=
    (hf.1 _ h).differentiableAt.hasDerivAt.comp a hw
  have h₁ := (comp hu.fun_neg (neg_lt_one ha)).const_mul 2
  have h₂ := (comp hv.fun_neg (neg_lt_one hb)).const_mul 2
  have h₃ := (comp (hu.mul hv) (prod_lt_one ha hb)).const_mul 4
  have h₄ := comp (((hu.pow 2).const_mul 2).sub_const 1) (quad_lt_one ha)
  have h₅ := comp (((hv.pow 2).const_mul 2).sub_const 1) (quad_lt_one hb)
  refine ((((h₁.fun_add h₂).fun_add h₃).fun_add h₄).fun_add h₅).congr_deriv ?_
  simp only [G, Pi.mul_apply, Pi.pow_apply]
  rw [mul_comm (B a) (A a)]
  ring

private lemma positive_subset : Ioo (0 : ℝ) 1 ⊆ unitI :=
  Ioo_subset_Ioo_left (by norm_num)

private lemma original_root (hf : AnalyticPotential f) (hB : CoordinateCurve f s B)
    (ha : a ∈ Icc 0 s) : B a ∈ Ioo (0 : ℝ) 1 ∧ G f a (B a) = 0 := by
  have hs : s ∈ Icc 0 s := ⟨hB.1.1.le, le_rfl⟩
  have hr := hB.2.2.1 a ha
  have hsB : s ≤ B a := (hB.2.2.1 s hs).1.1.trans (hB.2.2.2.1.antitoneOn ha hs ha.2)
  have hb : B a ∈ Ioo (0 : ℝ) 1 := ⟨hB.1.1.trans_le hsB, hr.1.2.trans_lt (by norm_num)⟩
  have ha' : a ∈ unitI := Icc_subset_Ioo (by norm_num) (hB.1.2.trans (by norm_num)) ha
  have hd : HasDerivAt (depthEnergy f a) (G f a (B a)) (B a) := by
    simpa only [zero_mul, one_mul, zero_add] using
      energy_deriv hf (hasDerivAt_const (B a) a) (hasDerivAt_id' (B a)) ha' (positive_subset hb)
  exact ⟨hb, hd.deriv.symm.trans ((hr.2 (B a) ⟨hb.1.le, hr.1.2⟩).mpr rfl)⟩

private lemma deriv_mono (hf : AnalyticPotential f) : StrictMonoOn (deriv f) (Iio 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Iio _) hf.1.deriv.continuousOn ?_
  exact fun t ht => (hf.2 t (interior_subset ht)).2.1

private lemma deriv_le (hf : AnalyticPotential f) {x y : ℝ} (h : x ≤ y) (hy : y < 1) :
    deriv f x ≤ deriv f y :=
  (deriv_mono hf).monotoneOn (h.trans_lt hy) hy h

/-- A single section below 1 gives the upper sign for all negative depths.
This avoids taking a limit of the potential at the edge of its domain. -/
private lemma positive_section (hf : AnalyticPotential f) :
    ∃ b ∈ Ioo (0 : ℝ) 1, ∀ a ∈ Icc (-(1 / 2)) 0, 0 < G f a b := by
  have hg := deriv_mono hf
  have hn : -(1 / 2 : ℝ) ∈ Iio 1 := by norm_num
  have hp : (1 / 2 : ℝ) ∈ Iio 1 := by norm_num
  have h₀ : (0 : ℝ) ∈ Iio 1 := by norm_num
  have hd : 0 < 2 * deriv f (1 / 2) := mul_pos (by norm_num) (hf.2 _ hp).1
  have hρ : (deriv f (-(1 / 2)) + deriv f 0) / (2 * deriv f (1 / 2)) < 1 := by
    rw [div_lt_one hd, two_mul]
    exact add_lt_add (hg hn hp (by norm_num)) (hg h₀ hp (by norm_num))
  obtain ⟨b, hmax, hb⟩ := exists_between (max_lt (by norm_num : (7 / 8 : ℝ) < 1) hρ)
  obtain ⟨hb₁, hb₂⟩ := max_lt_iff.mp hmax
  have hb₀ : 0 < b := by linarith only [hb₁]
  have hu : b ∈ unitI := positive_subset ⟨hb₀, hb⟩
  refine ⟨b, ⟨hb₀, hb⟩, ?_⟩
  intro a ha
  have hab : a * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.2 hb₀.le
  have hq : 1 / 2 ≤ 2 * b ^ 2 - 1 := by nlinarith only [hb₁]
  have h₁ := deriv_le hf (show -b ≤ -(1 / 2) by linarith only [hb₁]) hn
  have h₂ := mul_le_mul_of_nonpos_left
    (deriv_le hf hab zero_lt_one) ha.2
  have h₃ := mul_le_mul_of_nonneg_right ha.1 (hf.2 0 zero_lt_one).1.le
  have h₄ := mul_le_mul_of_nonneg_left (deriv_le hf hq (quad_lt_one hu)) hb₀.le
  unfold G
  linarith only [h₁, h₂, h₃, h₄, (div_lt_iff₀ hd).mp hb₂]

private lemma negative_root (hf : AnalyticPotential f) (ha : a ∈ Icc (-(1 / 2)) 0) :
    ∃ b ∈ Ioo (0 : ℝ) 1, G f a b = 0 := by
  obtain ⟨c, hc, hp⟩ := positive_section hf
  have ha' : a ∈ unitI := Icc_subset_Ioo (by norm_num) zero_lt_one ha
  have hcont := (G_cont hf ha').mono (Icc_subset_Ioo (by norm_num : (-1 : ℝ) < 0) hc.2)
  have hn : G f a 0 < 0 := by
    simp only [G, neg_zero, mul_zero, zero_mul, add_zero]
    have h₀ := (hf.2 0 zero_lt_one).1
    linarith only [h₀, mul_nonpos_of_nonpos_of_nonneg ha.2 h₀.le]
  obtain ⟨b, hb, hz⟩ := intermediate_value_Ioo hc.1.le hcont ⟨hn, hp a ha⟩
  exact ⟨b, ⟨hb.1, hb.2.trans hc.2⟩, hz⟩

/-- Convexity of the first derivative gives the midpoint comparison for the
horizontal energy derivative on the left endpoint. -/
private lemma left_sign (hf : AnalyticPotential f) (hb : b ∈ Ioo (0 : ℝ) 1) :
    G f b (-(1 / 2)) < 0 := by
  have hc : StrictConvexOn ℝ (Iio 1) (deriv f) :=
    strictConvexOn_of_deriv2_pos (convex_Iio _) hf.1.deriv.continuousOn
      (fun t ht => (hf.2 t (interior_subset ht)).2.2)
  have hm := hc.convexOn.2 (by norm_num : -(1 / 2 : ℝ) ∈ Iio 1)
    (by norm_num : (1 / 2 : ℝ) ∈ Iio 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, show (1 / 2 : ℝ) * -(1 / 2) + 1 / 2 * (1 / 2) = 0 by norm_num] at hm
  have ht : b * -(1 / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.1.le (by norm_num)
  have hle := deriv_le hf ht zero_lt_one
  have hlt := (mul_le_mul_of_nonneg_left hle hb.1.le).trans_lt
    (mul_lt_mul_of_pos_right hb.2 (hf.2 0 zero_lt_one).1)
  unfold G
  rw [neg_neg, show 2 * (-(1 / 2) : ℝ) ^ 2 - 1 = -(1 / 2) by norm_num]
  linarith only [hm, hlt]

/-- The root condition is open in the first coordinate. Every choice of
admissible roots agrees locally with the analytic implicit function. -/
private def locus (f : ℝ → ℝ) : Set ℝ :=
  {a ∈ unitI | ∃ b ∈ Ioo (0 : ℝ) 1, G f a b = 0}

private lemma root_neighborhood (hf : AnalyticPotential f) {C : ℝ → ℝ}
    (hC : ∀ x ∈ locus f, C x ∈ Ioo (0 : ℝ) 1 ∧ G f x (C x) = 0) (ha : a ∈ locus f) :
    locus f ∈ 𝓝 a ∧ AnalyticAt ℝ C a := by
  obtain ⟨hb, hz⟩ := hC a ha
  obtain ⟨d, hd, hp⟩ := G_deriv hf ha.1 (positive_subset hb)
  obtain ⟨ψ, hψ, hA, hroot⟩ := analytic_implicit
    (G_analytic hf ha.1 (positive_subset hb)) hz hd hp.ne'
  have hψmem : ∀ᶠ x in 𝓝 a, ψ x ∈ Ioo (0 : ℝ) 1 :=
    hA.continuousAt (isOpen_Ioo.mem_nhds (hψ.symm ▸ hb))
  have he : ∀ᶠ x in 𝓝 a, x ∈ locus f ∧ ψ x = C x := by
    filter_upwards [isOpen_Ioo.mem_nhds ha.1, hψmem, hroot] with x hx hm hG
    have hx' : x ∈ locus f := ⟨hx, ψ x, hm, hG⟩
    exact ⟨hx', (G_mono hf hx).injOn (positive_subset hm) (positive_subset (hC x hx').1)
      (hG.trans (hC x hx').2.symm)⟩
  exact ⟨he.mono fun _ h => h.1, hA.congr (he.mono fun _ h => h.2)⟩

private lemma extend_interval {U : Set ℝ} {l r : ℝ} (hlr : l ≤ r) (hsub : Icc l r ⊆ U)
    (hopen : ∀ x ∈ U, U ∈ 𝓝 x) : ∃ lo hi, lo < l ∧ r < hi ∧ Ioo lo hi ⊆ U := by
  obtain ⟨lo, hlo, hleft⟩ := exists_Ioc_subset_of_mem_nhds (hopen l (hsub ⟨le_rfl, hlr⟩))
    (exists_lt l)
  obtain ⟨hi, hhi, hright⟩ := exists_Ico_subset_of_mem_nhds (hopen r (hsub ⟨hlr, le_rfl⟩))
    (exists_gt r)
  refine ⟨lo, hi, hlo, hhi, ?_⟩
  intro a ha
  rcases le_total a l with h | h
  · exact hleft ⟨ha.1, h⟩
  rcases le_total a r with h' | h'
  · exact hsub ⟨h, h'⟩
  · exact hright ⟨h', ha.2⟩

theorem n04 : n04Spec := by
  intro f s B hf hB
  have hls : -(1 / 2) ≤ s := (by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hB.1.1.le
  have sub : Icc (-(1 / 2)) s ⊆ locus f := by
    intro a ha
    refine ⟨Icc_subset_Ioo (by norm_num) (hB.1.2.trans (by norm_num)) ha, ?_⟩
    rcases le_total a 0 with h | h
    · exact negative_root hf ⟨ha.1, h⟩
    · exact ⟨B a, original_root hf hB ⟨h, ha.2⟩⟩
  choose! C hC hG using (fun x (hx : x ∈ locus f) => hx.2)
  have localC := fun x (hx : x ∈ locus f) =>
    root_neighborhood (C := C) hf (fun t ht => ⟨hC t ht, hG t ht⟩) hx
  obtain ⟨lo, hi, hlo, hhi, hU⟩ := extend_interval hls sub (fun x hx => (localC x hx).1)
  refine ⟨lo, hi, C, hlo, hhi, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hx := sub (Icc_subset_Icc_left (by norm_num : -(1 / 2 : ℝ) ≤ 0) ha)
    obtain ⟨hb, hz⟩ := original_root hf hB ha
    exact (G_mono hf hx.1).injOn (positive_subset (hC a hx)) (positive_subset hb)
      ((hG a hx).trans hz.symm)
  · exact fun x hx => (localC x (hU hx)).2
  · exact fun x hx => energy_analytic hf (hU hx).1 (positive_subset (hC x (hU hx)))
      (localC x (hU hx)).2
  · have hx := sub (left_mem_Icc.mpr hls)
    have hd := energy_deriv hf (hasDerivAt_id' _) (localC _ hx).2.differentiableAt.hasDerivAt
      hx.1 (positive_subset (hC _ hx))
    rw [hG _ hx, mul_zero, add_zero, one_mul] at hd
    exact hd.deriv.trans_lt (left_sign hf (hC _ hx))

end

end FivePointMonotone.Solutions.PhaseDiagram.N
