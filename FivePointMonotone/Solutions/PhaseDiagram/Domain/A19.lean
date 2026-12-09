import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FinCases

open FivePointMonotone.PhaseDiagram.Domain Set Filter MeasureTheory
open scoped Topology

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain
namespace A19

/-- Subtracting a scalar multiple of the function from its derivative
amounts to applying Rolle's theorem after multiplication by an exponential. -/
private lemma between_zeros {f g : ℝ → ℝ} {u a b : ℝ}
    (hf : ∀ x, HasDerivAt f (g x + u * f x) x)
    (hab : a < b) (ha : f a = 0) (hb : f b = 0) :
    ∃ t ∈ Ioo a b, g t = 0 := by
  let F := fun x => Real.exp (-u * x) * f x
  have hd (x : ℝ) : HasDerivAt F (Real.exp (-u * x) * g x) x := by
    convert (((hasDerivAt_id' x).const_mul (-u)).exp.mul (hf x)) using 1
    ring
  obtain ⟨t, ht, hz⟩ := exists_hasDerivAt_eq_zero (f := F)
    (f' := fun x => Real.exp (-u * x) * g x) hab
    (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
    (by simp [F, ha, hb]) (fun x _ => hd x)
  exact ⟨t, ht, (mul_eq_zero.mp hz).resolve_left (Real.exp_ne_zero _)⟩

/-- If the weighted derivative cannot have three distinct zeros, three
distinct zeros of the original function are simple and exhaust its roots. -/
private lemma three_simple {f g : ℝ → ℝ} {u : ℝ}
    (hf : ∀ x, HasDerivAt f (g x + u * f x) x)
    (hg : ∀ a b c, a < b → b < c → g a = 0 → g b = 0 → g c = 0 → False)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) (ha : f a = 0) (hb : f b = 0) (hc : f c = 0) :
    (∀ y, f y = 0 → y = a ∨ y = b ∨ y = c) ∧
      deriv f a ≠ 0 ∧ deriv f b ≠ 0 ∧ deriv f c ≠ 0 := by
  obtain ⟨s, hs, hs0⟩ := between_zeros hf hab ha hb
  obtain ⟨t, ht, ht0⟩ := between_zeros hf hbc hb hc
  have hst := hs.2.trans ht.1
  simp only [(hf _).deriv, ha, hb, hc, mul_zero, add_zero]
  refine ⟨?_, fun h => hg a s t hs.1 hst h hs0 ht0,
    fun h => hg s b t hs.2 ht.1 hs0 h ht0, fun h => hg s t c hst ht.2 hs0 ht0 h⟩
  intro y hy
  rcases lt_trichotomy y a with hya | rfl | hay
  · obtain ⟨r, hr, hr0⟩ := between_zeros hf hya hy ha
    exact (hg r s t (hr.2.trans hs.1) hst hr0 hs0 ht0).elim
  · exact Or.inl rfl
  rcases lt_trichotomy y b with hyb | rfl | hby
  · obtain ⟨r, hr, hr0⟩ := between_zeros hf hay ha hy
    obtain ⟨q, hq, hq0⟩ := between_zeros hf hyb hy hb
    exact (hg r q t (hr.2.trans hq.1) (hq.2.trans ht.1) hr0 hq0 ht0).elim
  · exact Or.inr (Or.inl rfl)
  rcases lt_trichotomy y c with hyc | rfl | hcy
  · obtain ⟨r, hr, hr0⟩ := between_zeros hf hby hb hy
    obtain ⟨q, hq, hq0⟩ := between_zeros hf hyc hy hc
    exact (hg s r q (hs.2.trans hr.1) (hr.2.trans hq.1) hs0 hr0 hq0).elim
  · exact Or.inr (Or.inr rfl)
  · obtain ⟨r, hr, hr0⟩ := between_zeros hf hcy hc hy
    exact (hg s t r hst (ht.2.trans hr.1) hs0 ht0 hr0).elim

private lemma identically_zero {f g : ℝ → ℝ} {u a : ℝ}
    (hf : ∀ x, HasDerivAt f (g x + u * f x) x) (ha : f a = 0) (hg : ∀ x, g x = 0) :
    ∀ x, f x = 0 := by
  let F := fun x => Real.exp (-u * x) * f x
  have hd (x : ℝ) : HasDerivAt F 0 x := by
    convert (((hasDerivAt_id' x).const_mul (-u)).exp.mul (hf x)) using 1
    rw [hg]
    ring
  intro x
  have hx := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) x a
  simpa [F, ha, Real.exp_ne_zero] using hx

/-- Four weighted differentiations remove the four sign changes.
The last transform has one sign, and vanishing at one point forces it to vanish everywhere. -/
private lemma four_steps {f g h k l : ℝ → ℝ} {u v w z : ℝ}
    (hf : ∀ x, HasDerivAt f (g x + u * f x) x)
    (hg : ∀ x, HasDerivAt g (h x + v * g x) x)
    (hh : ∀ x, HasDerivAt h (k x + w * h x) x)
    (hk : ∀ x, HasDerivAt k (l x + z * k x) x)
    (hl : ∀ t, l t = 0 → ∀ x, l x = 0)
    (a b c : ℝ) (hab : a < b) (hbc : b < c)
    (ha : f a = 0) (hb : f b = 0) (hc : f c = 0)
    (hd : deriv f c = 0) (hne : ∃ y, f y ≠ 0) :
    (∀ y, f y = 0 → y = a ∨ y = b ∨ y = c) ∧ deriv (deriv f) c ≠ 0 := by
  have hgc : g c = 0 := by simpa [(hf c).deriv, hc] using hd
  obtain ⟨s, hs, hs0⟩ := between_zeros hf hab ha hb
  obtain ⟨t, ht, ht0⟩ := between_zeros hf hbc hb hc
  have hst := hs.2.trans ht.1
  -- Three roots of h would give a root of l. Propagating vanishing backwards
  -- would contradict the nonzero value of f, even if all mass lay at cuts.
  have hthree : ∀ p q r, p < q → q < r → h p = 0 → h q = 0 → h r = 0 → False := by
    intro p q r hpq hqr hp hq hr
    obtain ⟨i, hi, hi0⟩ := between_zeros hh hpq hp hq
    obtain ⟨j, hj, hj0⟩ := between_zeros hh hqr hq hr
    obtain ⟨d, _, hd0⟩ := between_zeros hk (hi.2.trans hj.1) hi0 hj0
    obtain ⟨y, hy⟩ := hne
    exact hy (identically_zero hf ha (identically_zero hg hgc
      (identically_zero hh hp (identically_zero hk hi0 (hl d hd0)))) y)
  obtain ⟨hroots, _, _, hdc⟩ := three_simple hg hthree hst ht.2 hs0 ht0 hgc
  constructor
  · intro y hy
    rcases lt_trichotomy y a with hya | rfl | hay
    · obtain ⟨r, hr, hr0⟩ := between_zeros hf hya hy ha
      exact ((hroots r hr0).elim (hr.2.trans hs.1).ne (fun h =>
        h.elim (hr.2.trans (hab.trans ht.1)).ne (hr.2.trans (hab.trans hbc)).ne)).elim
    · exact Or.inl rfl
    rcases lt_trichotomy y b with hyb | rfl | hby
    · obtain ⟨r, hr, hr0⟩ := between_zeros hf hay ha hy
      obtain ⟨q, hq, hq0⟩ := between_zeros hf hyb hy hb
      have hrs := (hroots r hr0).resolve_right fun h =>
        h.elim ((hr.2.trans hyb).trans ht.1).ne ((hr.2.trans hyb).trans hbc).ne
      have hqs := (hroots q hq0).resolve_right fun h =>
        h.elim (hq.2.trans ht.1).ne (hq.2.trans hbc).ne
      exact ((hr.2.trans hq.1).ne (hrs.trans hqs.symm)).elim
    · exact Or.inr (Or.inl rfl)
    rcases lt_trichotomy y c with hyc | rfl | hcy
    · obtain ⟨r, hr, hr0⟩ := between_zeros hf hby hb hy
      obtain ⟨q, hq, hq0⟩ := between_zeros hf hyc hy hc
      have hrt := ((hroots r hr0).resolve_left (hs.2.trans hr.1).ne').resolve_right
        (hr.2.trans hyc).ne
      have hqt := ((hroots q hq0).resolve_left ((hs.2.trans hby).trans hq.1).ne').resolve_right
        hq.2.ne
      exact ((hr.2.trans hq.1).ne (hrt.trans hqt.symm)).elim
    · exact Or.inr (Or.inr rfl)
    · obtain ⟨r, hr, hr0⟩ := between_zeros hf hcy hc hy
      exact ((hroots r hr0).elim ((hst.trans ht.2).trans hr.1).ne'
        (fun h => h.elim (ht.2.trans hr.1).ne' hr.1.ne')).elim
  · have he : deriv f = fun x => g x + u * f x := funext fun x => (hf x).deriv
    have hd2 : HasDerivAt (deriv f) (deriv g c + u * deriv f c) c := by
      rw [he]
      exact (hg c).differentiableAt.hasDerivAt.add ((hf c).const_mul u)
    rw [hd2.deriv, hd, mul_zero, add_zero]
    exact hdc

noncomputable section

private lemma integrable_on_block {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hs : ∀ᵐ y ∂μ, y ∈ Icc a b) {p : ℝ → ℝ} (hp : Continuous p) (t : ℝ) :
    Integrable (fun y => p y * gaussian t y) μ := by
  have hc : Continuous (fun y => p y * gaussian t y) :=
    hp.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id'))
  have hi : IntegrableOn (fun y => p y * gaussian t y) (Icc a b) μ :=
    hc.continuousOn.integrableOn_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at hi

/-- On each block, differentiate under the integral on a compact rectangle
around the exponent. The resulting factor is written as (y - u) + u. -/
private lemma deriv_block {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hs : ∀ᵐ y ∂μ, y ∈ Icc a b) {p : ℝ → ℝ} (hp : Continuous p) (u t : ℝ) :
    HasDerivAt (fun s => ∫ y, p y * gaussian s y ∂μ)
      ((∫ y, p y * (y - u) * gaussian t y ∂μ) + u * (∫ y, p y * gaussian t y ∂μ)) t := by
  let F := fun s y => p y * gaussian s y
  let D := fun s y => p y * (y - u) * gaussian s y + u * (p y * gaussian s y)
  have hi (s : ℝ) : Integrable (F s) μ := integrable_on_block hs hp s
  have hj : Integrable (fun y => p y * (y - u) * gaussian t y) μ :=
    integrable_on_block hs (hp.mul (continuous_id'.sub continuous_const)) t
  have hd : Continuous (fun q : ℝ × ℝ => D q.1 q.2) := by
    dsimp [D, gaussian]
    fun_prop
  have hc : IsCompact (Icc (t - 1) (t + 1) ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hd.continuousOn
  have ht : Icc (t - 1) (t + 1) ∈ 𝓝 t :=
    Icc_mem_nhds (sub_lt_self t one_pos) (lt_add_of_pos_right t one_pos)
  have hdiff (y s : ℝ) : HasDerivAt (fun r => F r y) (D s y) s := by
    dsimp [D, F, gaussian]
    convert (((hasDerivAt_id' s).mul_const y).exp.const_mul (p y)) using 1
    ring
  rw [← integral_const_mul, ← integral_add hj ((hi t).const_mul u)]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => C) ht
    (Eventually.of_forall fun s => (hi s).aestronglyMeasurable) (hi t)
    (hj.add ((hi t).const_mul u)).aestronglyMeasurable
    (hs.mono fun y hy s hs' => hC (s, y) ⟨hs', hy⟩) (integrable_const C)
    (Eventually.of_forall fun y s _ => hdiff y s)).2

private def transform (μ : Fin 5 → Measure ℝ) (p : Fin 5 → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∫ y, p i y * gaussian t y ∂μ i

private def cut (u : ℝ) (p : Fin 5 → ℝ → ℝ) (i : Fin 5) (y : ℝ) : ℝ :=
  p i y * (y - u)

private lemma cut_continuous {p : Fin 5 → ℝ → ℝ} (hp : ∀ i, Continuous (p i)) (u : ℝ) :
    ∀ i, Continuous (cut u p i) :=
  fun i => (hp i).mul (continuous_id'.sub continuous_const)

private lemma deriv_transform {μ : Fin 5 → Measure ℝ} {x : Fin 6 → ℝ}
    (hμ : ∀ i, IsFiniteMeasure (μ i))
    (hs : ∀ i : Fin 5, ∀ᵐ y ∂μ i, y ∈ Icc (x i.castSucc) (x i.succ))
    {p : Fin 5 → ℝ → ℝ} (hp : ∀ i, Continuous (p i)) (u t : ℝ) :
    HasDerivAt (transform μ p) (transform μ (cut u p) t + u * transform μ p t) t := by
  unfold transform
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => deriv_block (hs i) (hp i) u t

/-- Each nonnegative block must vanish separately. Since exponentials are
strictly positive, its weight then vanishes almost everywhere for that measure. -/
private lemma transform_zero {μ : Fin 5 → Measure ℝ} {x : Fin 6 → ℝ}
    (hμ : ∀ i, IsFiniteMeasure (μ i))
    (hs : ∀ i : Fin 5, ∀ᵐ y ∂μ i, y ∈ Icc (x i.castSucc) (x i.succ))
    {p : Fin 5 → ℝ → ℝ} (hp : ∀ i, Continuous (p i))
    (hn : ∀ i : Fin 5, ∀ y ∈ Icc (x i.castSucc) (x i.succ), 0 ≤ p i y)
    (t : ℝ) (ht : transform μ p t = 0) (s : ℝ) : transform μ p s = 0 := by
  have hnn (i : Fin 5) : 0 ≤ᵐ[μ i] fun y => p i y * gaussian t y :=
    (hs i).mono fun y hy => mul_nonneg (hn i y hy) (Real.exp_pos _).le
  unfold transform at ht ⊢
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => integral_nonneg_of_ae (hnn i))).mp ht
  refine Finset.sum_eq_zero fun i hi => integral_eq_zero_of_ae ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hnn i)
    (integrable_on_block (hs i) (hp i) t)).mp (hzero i hi)
  filter_upwards [hz] with y hy
  change p i y * gaussian t y = 0 at hy
  have hy0 := (mul_eq_zero.mp hy).resolve_right (Real.exp_ne_zero _)
  exact mul_eq_zero_of_left hy0 _

private def signs (i : Fin 5) (_ : ℝ) : ℝ := (-1 : ℝ) ^ (i : ℕ)

/-- The four factors cancel the alternating signs on the five closed blocks.
Shared endpoints contribute zero, including when some cuts coincide. -/
private lemma final_nonneg {x : Fin 6 → ℝ} (hx : Monotone x)
    (i : Fin 5) (y : ℝ) (hy : y ∈ Icc (x i.castSucc) (x i.succ)) :
    0 ≤ cut (x 4) (cut (x 3) (cut (x 2) (cut (x 1) signs))) i y := by
  have h12 : x 1 ≤ x 2 := hx (by decide)
  have h23 : x 2 ≤ x 3 := hx (by decide)
  have h34 : x 3 ≤ x 4 := hx (by decide)
  have left {a b : ℝ} (hab : a ≤ b) (hb : b ≤ y) : 0 ≤ (y - a) * (y - b) :=
    mul_nonneg (sub_nonneg.mpr (hab.trans hb)) (sub_nonneg.mpr hb)
  have right {a b : ℝ} (hab : a ≤ b) (ha : y ≤ a) : 0 ≤ (y - a) * (y - b) :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha) (sub_nonpos.mpr (ha.trans hab))
  fin_cases i <;> norm_num [cut, signs] <;> rw [mul_assoc]
  · change y ∈ Icc (x 0) (x 1) at hy
    exact mul_nonneg (right h12 hy.2) (right h34 (hy.2.trans (h12.trans h23)))
  · change y ∈ Icc (x 1) (x 2) at hy
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr hy.1) (sub_nonpos.mpr hy.2)) (right h34 (hy.2.trans h23))
  · change y ∈ Icc (x 2) (x 3) at hy
    exact mul_nonneg (left h12 hy.1) (right h34 hy.2)
  · change y ∈ Icc (x 3) (x 4) at hy
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((h12.trans h23).trans hy.1))
        (sub_nonneg.mpr (h23.trans hy.1)))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1) (sub_nonpos.mpr hy.2))
  · change y ∈ Icc (x 4) (x 5) at hy
    exact mul_nonneg (left h12 ((h23.trans h34).trans hy.1)) (left h34 hy.1)

end
end A19

open A19

/-- Four weighted derivatives exhaust the sign changes of the five Laplace blocks. -/
theorem a19 : a19Spec := by
  intro μ x hx hμ hsupport J
  have hs : ∀ i : Fin 5, ∀ᵐ y ∂μ i, y ∈ Icc (x i.castSucc) (x i.succ) :=
    fun i => ae_iff.mpr (hsupport i)
  have hJ : J = transform μ signs := by
    funext t
    simp only [J, transform, signs, integral_const_mul]
  rw [hJ]
  have h₀ : ∀ i, Continuous (signs i) := fun _ => continuous_const
  have h₁ := cut_continuous h₀ (x 1)
  have h₂ := cut_continuous h₁ (x 2)
  have h₃ := cut_continuous h₂ (x 3)
  have h₄ := cut_continuous h₃ (x 4)
  exact four_steps (deriv_transform hμ hs h₀ (x 1)) (deriv_transform hμ hs h₁ (x 2))
    (deriv_transform hμ hs h₂ (x 3)) (deriv_transform hμ hs h₃ (x 4))
    (transform_zero hμ hs h₄ (final_nonneg hx))

end FivePointMonotone.Solutions.PhaseDiagram.Domain
