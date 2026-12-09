import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import FivePointMonotone.Solutions.Foundation.F1
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# PD-A13. Gaussian phases and realizable shapes

A supporting inequality first restricts the positive spectrum to its contact
set. On the boundary a single competitor then rules out all contact mass.
After this exclusion, stationarity for a Dirac spectrum leaves only the
triangular bipyramid and a square. The radial equation parametrizes all
subcritical square depths, and the two-Gaussian construction realizes the
off-diagonal interior.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone.Foundation FivePointMonotone.PhaseDiagram
open FivePointMonotone.PhaseDiagram.Domain Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section
namespace A13

variable {V : ℝ → ℝ} {ν : Measure ℝ} {a b s l t m v : ℝ} {A L : ℝ → ℝ}

/-! The physical potentials and the passage from family to sphere. -/

private lemma pull_single (v : ℝ) : pullbackPotential (distanceGaussian v) = gaussian v := by
  ext x
  unfold pullbackPotential distanceGaussian
  rw [show 1 - (2 - 2*x)/2 = x by ring]

private lemma single_deriv (v x : ℝ) :
    HasDerivAt (distanceGaussian v) ((-v/2) * distanceGaussian v x) x := by
  unfold distanceGaussian gaussian
  convert ((((hasDerivAt_id' x).div_const 2).const_sub 1).const_mul v).exp using 1
  ring

private lemma pair_iterate (l k u v : ℝ) (n : ℕ) :
    deriv^[n] (twoDistanceGaussians l k u v) =
      fun x => (u * (-l/2)^n) * distanceGaussian l x +
        (v * (-k/2)^n) * distanceGaussian k x := by
  induction n with
  | zero => ext x; simp [twoDistanceGaussians]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext x
    refine Eq.trans (((single_deriv l x).const_mul (u * (-l/2)^n)).add
      ((single_deriv k x).const_mul (v * (-k/2)^n))).deriv ?_
    ring

private lemma positive_pair {l k u v : ℝ} (hl : 0 < l) (hk : 0 < k) (hu : 0 < u)
    (hv : 0 ≤ v) : PositiveHalfline (twoDistanceGaussians l k u v) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ContDiff.contDiffOn ?_
    unfold twoDistanceGaussians distanceGaussian gaussian
    fun_prop
  · intro n x _
    rw [pair_iterate]
    have e (r w : ℝ) :
        (-1 : ℝ)^n * ((w * (-r/2)^n) * distanceGaussian r x) =
          w * (r/2)^n * distanceGaussian r x := by
      rw [show r/2 = -1 * (-r/2) by ring, mul_pow]
      ring
    rw [mul_add, e, e]
    unfold distanceGaussian gaussian
    positivity
  · have drop (r : ℝ) (hr : 0 < r) : distanceGaussian r 2 < distanceGaussian r 1 := by
      unfold distanceGaussian gaussian
      exact Real.exp_lt_exp.mpr (by linarith)
    exact ⟨2, 1, by norm_num, by norm_num,
      (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (drop l hl) hu)
        (mul_le_mul_of_nonneg_left (drop k hk).le hv)).ne⟩

private lemma positive_single (hv : 0 < v) : PositiveHalfline (distanceGaussian v) := by
  have he : twoDistanceGaussians v v 1 0 = distanceGaussian v := by
    ext x
    simp [twoDistanceGaussians]
  rw [← he]
  exact positive_pair hv hv one_pos le_rfl

private lemma single_spectrum (hv : 0 < v) :
    gaussianSpectrum (distanceGaussian v) (Measure.dirac v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Measure.dirac_apply', hv.not_gt]
  · simp [Measure.dirac_apply', hv]
  · intro x _ n
    exact integrable_dirac eNorm_lt_top
  · intro x _
    rw [integral_dirac, pull_single]

private lemma realize (red : SphericalReduction) (hV : PositiveHalfline V) {p : Param}
    (hp : isMinOn (pullbackPotential V) domain p) : p ∈ realizable :=
  ⟨hp.1, V, hV, ((red V hV).1 p hp.1).1.mpr hp⟩

private lemma congruent_min (red : SphericalReduction) (hV : PositiveHalfline V)
    {p : Param} (hp : isMinOn (pullbackPotential V) domain p)
    {X : Config} (hx : Valid X) (hc : Congruent X (depthConfig p.1 p.2)) :
    IsMinimizer (pullbackPotential V) X := by
  have hm := ((red V hV).1 p hp.1).1.mpr hp
  exact ⟨hx, fun Y hY =>
    (FivePointMonotone.Solutions.Foundation.f1.congruentEnergy _ _ _ hc).le.trans (hm.2 Y hY)⟩

private lemma class_of_unique (red : SphericalReduction) (hV : PositiveHalfline V)
    {p : Param} (hp : uniqueMinOn (pullbackPotential V) domain p) :
    uniqueSphereClass V p := by
  intro X hx
  constructor
  · intro hX
    obtain ⟨q, hq, hc⟩ := (red V hV).2 X hx hX
    rwa [← (hp q).mp hq]
  · exact congruent_min red hV ((hp p).mpr rfl) hx

/-! R19. Integrate the supporting function, then compare with a fixed
competitor on its zero set. Both differences vanish at the zero atom. -/

private def IntegralEq (ν : Measure ℝ) (f : ℝ → ℝ) (y : ℝ) : Prop :=
  Integrable f ν ∧ (∫ x, f x ∂ν) = y

private lemma IntegralEq.add {f g : ℝ → ℝ} {x y : ℝ} (hf : IntegralEq ν f x)
    (hg : IntegralEq ν g y) : IntegralEq ν (fun r => f r + g r) (x + y) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private lemma IntegralEq.scale {f : ℝ → ℝ} {x : ℝ} (hf : IntegralEq ν f x) (c : ℝ) :
    IntegralEq ν (fun r => c * f r) (c * x) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

private lemma energy_integral (hs : gaussianSpectrum V ν) {p : Param} (hp : p ∈ domain) :
    IntegralEq ν (fun r => energyAt r p) (familyEnergy (pullbackPotential V) p) := by
  have atom (x : ℝ) (hx : x < 1) :
      IntegralEq ν (fun r => gaussian r x) (pullbackPotential V x) :=
    ⟨by simpa only [pow_zero, one_mul] using hs.2.2.1 x hx 0, (hs.2.2.2 x hx).symm⟩
  obtain ⟨ha, hab, hb⟩ := (show DepthDomain p.1 p.2 from hp)
  have h₁ := (atom (-p.1) (by linarith)).scale 2
  have h₂ := (atom (-p.2) (by linarith)).scale 2
  have h₃ := (atom (p.1 * p.2) (by nlinarith)).scale 4
  exact ((((h₁.add h₂).add h₃).add (atom (2 * p.1^2 - 1) (by nlinarith))).add
    (atom (2 * p.2^2 - 1) (by nlinarith)))

private lemma kernel_integrable (hs : gaussianSpectrum V ν) {p : Param}
    (hp : p ∈ domain) (hab : p.1 < p.2) : Integrable (fun r => r * kernel r p) ν := by
  have atom (x : ℝ) (hx : x < 1) : Integrable (fun r => r * gaussian r x) ν := by
    simpa only [pow_one] using hs.2.2.1 x hx 1
  have term (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) : Integrable (fun r => r * h r x) ν := by
    have h₁ := (atom (-x) (by linarith)).const_mul x
    have h₂ := (atom (2 * x^2 - 1) (by nlinarith)).const_mul (2 * x^2)
    refine (h₁.sub h₂).congr (Eventually.of_forall ?_)
    intro r
    simp only [h, Pi.sub_apply]
    ring
  obtain ⟨ha, hle, hb⟩ := (show DepthDomain p.1 p.2 from hp)
  have h₁ := term p.1 ha (hle.trans hb)
  have h₂ := term p.2 (ha.trans hle) hb
  simpa only [kernel, ite_eq_right hab.ne, Pi.sub_apply, ← mul_div_assoc, mul_sub] using
    (h₁.sub h₂).div_const (p.2 - p.1)

private lemma endpoint_mem : endpoint ∈ domain := by
  norm_num [domain, triangle, endpoint, DepthDomain]

private lemma ae_zero {f : ℝ → ℝ} (hi : Integrable f ν) (hf : 0 ≤ᵐ[ν] f)
    (hle : (∫ r, f r ∂ν) ≤ 0) : f =ᵐ[ν] 0 :=
  (integral_eq_zero_iff_of_nonneg_ae hf hi).mp (le_antisymm hle (integral_nonneg_of_ae hf))

/-- A single competitor that wins at all positive contact exponents suffices.
For a strict support there are no such exponents, so any competitor works. -/
private lemma support_exclusion (stat : StationarySpectrum) (hs : gaussianSpectrum V ν)
    {p q : Param} (hp : isMinOn (pullbackPotential V) domain p) (hab : p.1 < p.2)
    (hq : q ∈ domain) (β : ℝ)
    (hsup : ∀ r > 0, 0 ≤ gap r p + β * r * kernel r p)
    (hwin : ∀ r > 0, gap r p + β * r * kernel r p = 0 → energyAt r q < energyAt r p) :
    False := by
  have hnn : ∀ᵐ r ∂ν, 0 ≤ r := by
    rw [ae_iff]
    simpa only [not_le, Iio] using hs.1
  have hip := energy_integral hs hp.1
  have hiq := energy_integral hs hq
  have hg : Integrable (fun r => gap r p) ν :=
    hip.1.sub (energy_integral hs endpoint_mem).1
  have hk := (kernel_integrable hs hp.1 hab).const_mul β
  let F := fun r => gap r p + β * (r * kernel r p)
  have hF : 0 ≤ᵐ[ν] F := by
    filter_upwards [hnn] with r hr
    rcases hr.eq_or_lt with he | hr
    · subst r
      simp [F, gap, energyAt, familyEnergy, depthEnergy, gaussian]
    · simpa only [F, mul_assoc, Pi.zero_apply] using hsup r hr
  have hzero : F =ᵐ[ν] 0 := by
    apply ae_zero (f := F) (hg.add hk) hF
    obtain ⟨_, _, hgap, hker, _⟩ := stat V ν hs p hp
    unfold F
    rw [integral_add hg hk, integral_const_mul, hker hab, mul_zero, add_zero]
    exact hgap
  have hw : ∀ᵐ r ∂ν, 0 < r → energyAt r q < energyAt r p := by
    filter_upwards [hzero] with r hr
    intro hr'
    exact hwin r hr' (by simpa only [F, mul_assoc, Pi.zero_apply] using hr)
  have heq : (fun r => energyAt r p - energyAt r q) =ᵐ[ν] 0 := by
    apply ae_zero (f := fun r => energyAt r p - energyAt r q) (hip.1.sub hiq.1)
    · filter_upwards [hnn, hw] with r hr hr'
      rcases hr.eq_or_lt with he | hr
      · subst r
        simp [energyAt, familyEnergy, depthEnergy, gaussian]
      · exact sub_nonneg.mpr (hr' hr).le
    · rw [integral_sub hip.1 hiq.1, hip.2, hiq.2]
      exact sub_nonpos.mpr (hp.2 q hq)
  have hnone : ∀ᵐ r ∂ν, ¬ 0 < r := by
    filter_upwards [heq, hw] with r hr hr'
    exact fun hpos => (sub_pos.mpr (hr' hpos)).ne' hr
  exact hs.2.1 (by simpa only [not_not, Ioi] using ae_iff.mp hnone)

private structure Curve (t : ℝ) (A L : ℝ → ℝ) : Prop where
  shallow : t < 1/4
  bounds : ∀ b ∈ Ioo t (1/2), boundaryCandidate t (A b,b)
  separation : CurveSeparation t A L
  inside : ∀ p ∈ interiorBand t A, ∃ v, softAt v p
  lower : ∀ b ∈ Ioo t (1/2), ∃ q ∈ domain, energyAt (L b) q < energyAt (L b) (A b,b)

private lemma Curve.in_soft_domain (C : Curve t A L) {p : Param} (hp : p ∈ interiorBand t A) :
    p ∈ softIndexDomain := by
  obtain ⟨ha, hab, h⟩ := hp
  refine ⟨ha, hab, ?_⟩
  rcases h with h | ⟨htb, hb, he⟩
  · linarith [C.shallow]
  · have hsum : A p.2 + p.2 < 1/2 := (C.bounds p.2 ⟨htb, hb⟩).2.2.1
    linarith

private lemma Curve.exclusion (C : Curve t A L)
    (red : SphericalReduction) (repr : SpectralRepresentation) (stat : StationarySpectrum)
    (large : LargeDiagonalExclusion s l)
    (strip : ∀ V, PositiveHalfline V → ∀ p, isMinOn (pullbackPotential V) domain p →
      p.1 < p.2 → p ≠ endpoint → p.1 < t) : CoexistenceExclusion t A := by
  rintro ⟨a,b⟩ ⟨hp, V, hV, hglob⟩ hab hne
  change a < b at hab
  have hred := (red V hV).1 (a,b) hp
  have hm := hred.1.mp hglob
  have hshape : 0 < a ∧ b < 1/2 := by
    rcases hred.2 hm with ⟨ha, hb⟩ | ⟨_, he, _⟩ | ⟨ha, _, hb⟩
    · exact (hne (Prod.ext ha hb)).elim
    · exact (hab.ne he).elim
    · exact ⟨ha, hb⟩
  refine ⟨hshape.1, hab, ?_⟩
  rcases le_or_gt b t with hb | hb
  · exact .inl hb
  have hbt : b ∈ Ioo t (1/2) := ⟨hb, hshape.2⟩
  refine .inr ⟨hb, hshape.2, ?_⟩
  obtain ⟨ν, hν⟩ := repr V hV
  obtain ⟨hsup, hext⟩ := C.separation b hbt
  rcases lt_trichotomy a (A b) with h | h | h
  · exact h
  · subst a
    obtain ⟨q, hq, hw⟩ := C.lower b hbt
    refine (support_exclusion stat hν hm hab hq (boundaryBeta (A b,b) (L b))
      (fun r hr => (hsup r hr).1) ?_).elim
    intro r hr hzero
    rwa [(hsup r hr).2.mp hzero]
  · have hc : exteriorCandidate t (a,b) :=
      ⟨hshape.1, hab, hshape.2, strip V hV _ hm hab hne, (large V hV _ hm).2.2⟩
    obtain ⟨β, hβ⟩ := hext a h hc
    exact (support_exclusion stat hν hm hab endpoint_mem β (fun r hr => (hβ r hr).le)
      (fun r hr he => ((hβ r hr).ne' he).elim)).elim

/-! R24. On the full domain the relative neighborhood condition is automatic.
Absorb the shift of the hard Gaussian into its positive weight. -/

private lemma compact_domain : IsCompact domain := by
  have closed : IsClosed domain :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1/2)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1/2))).of_isClosed_subset closed ?_
  rintro p ⟨ha, hab, hb⟩
  exact ⟨⟨ha, hab.trans hb⟩, ha.trans hab, hb⟩

private lemma Curve.realize_two (C : Curve t A L) (red : SphericalReduction)
    (build : OffDiagonalGaussianConstruction) (p : Param) (hp : p ∈ interiorBand t A) :
    p ∈ realizable ∧ hasTwoGaussianRealization p := by
  obtain ⟨ha, hab, hsum⟩ := C.in_soft_domain hp
  have hb : p.2 < 1/2 := by linarith
  obtain ⟨l, hl, _, hmin, _, hr, ht, hbb, hvl⟩ := C.inside p hp
  have hrel : relativeInterior domain p := ⟨univ, isOpen_univ, mem_univ _, inter_subset_left⟩
  obtain ⟨K₀, hK₀⟩ := build domain compact_domain.isClosed (Subset.refl _) p ha hab hb
    hrel l hl hmin hr ht hbb hvl
  obtain ⟨K, hK⟩ := exists_gt K₀
  obtain ⟨v, u, hv, hvK, hu, huniq⟩ := hK₀ K hK
  have hKpos := hv.trans hvK
  let w := u / K * gaussian K (-z p)
  have hw : 0 < w := mul_pos (div_pos hu hKpos) (Real.exp_pos _)
  have hV := positive_pair hv hKpos one_pos hw.le
  have he : pullbackPotential (twoDistanceGaussians v K 1 w) =
      fun x => gaussian v x + u / K * gaussian K (x - z p) := by
    ext x
    change 1 * pullbackPotential (distanceGaussian v) x +
      w * pullbackPotential (distanceGaussian K) x = _
    rw [pull_single, pull_single, one_mul]
    simp only [w, gaussian, show K * (x - z p) = K * (-z p) + K * x by ring, Real.exp_add]
    ring
  rw [← he] at huniq
  exact ⟨realize red hV ((huniq p).mpr rfl),
    v, K, 1, w, hv, hvK, one_pos, hw, hV, class_of_unique red hV huniq⟩

/-! R26. The only candidates are the endpoint and a stationary square.
For a Gaussian use its own Dirac spectrum in the stationarity identities. -/

private lemma min_exists (v : ℝ) : ∃ p, isMinOn (gaussian v) domain p := by
  have hc : Continuous (energyAt v) := by
    unfold energyAt familyEnergy depthEnergy gaussian
    fun_prop
  obtain ⟨p, hp, hmin⟩ := compact_domain.exists_isMinOn ⟨endpoint, endpoint_mem⟩ hc.continuousOn
  exact ⟨p, hp, fun _ hq => hmin hq⟩

private lemma Curve.no_interior_min (C : Curve t A L)
    (soft : SoftIndexTheory) {p : Param} (hp : p ∈ interiorBand t A)
    (hv : 0 < v) (hker : kernel v p = 0) (hm : isMinOn (gaussian v) domain p) : False := by
  obtain ⟨ha, hab, hsum⟩ := C.in_soft_domain hp
  have hb := ha.trans hab
  obtain ⟨w, hw, hkw, _, _, hr, _⟩ := C.inside p hp
  obtain ⟨S, hS, _⟩ := soft
  have hu := (hS p (C.in_soft_domain hp)).2.2.2.1
  have he : w = v := ((hu w hw).1.mp hkw).trans ((hu v hv).1.mp hker).symm
  subst w
  have hmin : IsLocalMin (fun u => productEnergy v u p.2) (z p) := by
    have hz : 0 < z p := mul_pos ha hb
    have hz' : z p < p.2 * p.2 := mul_lt_mul_of_pos_right hab hb
    filter_upwards [Ioo_mem_nhds hz hz'] with u hu'
    have htrial : (u / p.2, p.2) ∈ domain :=
      ⟨(div_pos hu'.1 hb).le, ((div_lt_iff₀ hb).mpr hu'.2).le, by linarith⟩
    unfold productEnergy z
    rw [mul_div_cancel_right₀ _ hb.ne']
    exact hm.2 _ htrial
  exact hr.ne hmin.deriv_eq_zero

private def Candidates (s : ℝ) : Prop :=
  ∀ v > 0, ∀ p, isMinOn (gaussian v) domain p →
    p = endpoint ∨ ∃ x ∈ Ioc 0 s, p = square x ∧ radial x v = 0

private lemma Curve.candidates (C : Curve t A L) (red : SphericalReduction)
    (stat : StationarySpectrum) (soft : SoftIndexTheory) (large : LargeDiagonalExclusion s l)
    (coex : CoexistenceExclusion t A) : Candidates s := by
  intro v hv p hp
  have hV := positive_single hv
  have hm : isMinOn (pullbackPotential (distanceGaussian v)) domain p := by
    rwa [pull_single]
  obtain ⟨_, _, _, hk, hr⟩ := stat _ _ (single_spectrum hv) p hm
  rcases ((red _ hV).1 p hp.1).2 hm with ⟨ha, hb⟩ | ⟨ha, he, _⟩ | ⟨ha, hab, _⟩
  · exact .inl (Prod.ext ha hb)
  · refine .inr ⟨p.1, ⟨ha, (large _ hV p hm).1⟩, Prod.ext rfl he.symm, ?_⟩
    have h := hr he
    rw [integral_dirac] at h
    exact (mul_eq_zero.mp h).resolve_left hv.ne'
  · have hne : p ≠ endpoint := fun e => ha.ne' (congrArg Prod.fst e)
    have hi := coex p (realize red hV hm) hab hne
    have h := hk hab
    rw [integral_dirac] at h
    exact (C.no_interior_min soft hi hv ((mul_eq_zero.mp h).resolve_left hv.ne') hp).elim

/-- The square stationarity equation has at most one nonnegative depth. -/
private lemma radial_anti (hv : 0 < v) (ha : 0 ≤ a) (hab : a < b) :
    radial b v < radial a v := by
  have hsq := pow_le_pow_left₀ ha hab.le 2
  have gmono {x y : ℝ} (hxy : x ≤ y) : gaussian v x ≤ gaussian v y :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hv.le)
  have h₁ : gaussian v (-b) < gaussian v (-a) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (neg_lt_neg hab) hv)
  unfold radial
  rw [sub_eq_add_neg, sub_eq_add_neg]
  apply add_lt_add_of_lt_of_le h₁
  apply neg_le_neg
  exact mul_le_mul (by linarith)
    (add_le_add (gmono hsq) (gmono (by linarith)))
    (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by linarith)

private lemma root_unique (hv : 0 < v) (ha : 0 < a) (hb : 0 < b)
    (hra : radial a v = 0) (hrb : radial b v = 0) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact ((radial_anti hv ha.le h).ne (hrb.trans hra.symm)).elim
  · exact h
  · exact ((radial_anti hv hb.le h).ne (hra.trans hrb.symm)).elim

private def balance (s v : ℝ) : ℝ :=
  2 * s * (gaussian v (s + s^2) + gaussian v (s + 2*s^2 - 1))

private lemma radial_balance (s v : ℝ) :
    radial s v = gaussian v (-s) * (1 - balance s v) := by
  have aux (x : ℝ) : gaussian v (-s) * gaussian v (s + x) = gaussian v x := by
    unfold gaussian
    rw [← Real.exp_add]
    congr 1
    ring
  unfold radial balance
  rw [show s + 2*s^2 - 1 = s + (2*s^2 - 1) by ring, ← aux (s^2), ← aux (2*s^2-1)]
  ring

/-- By convexity in the exponent, below a root the normalized right hand
side lies strictly below one. Only the value at zero needs a strict bound. -/
private lemma radial_below (hs : 0 < s) (hs' : s < 1/4) (hv : 0 < v) (hvl : v < l)
    (hr : radial s l = 0) : 0 < radial s v := by
  have hl := hv.trans hvl
  rw [radial_balance] at hr ⊢
  have he : balance s l = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left (Real.exp_pos _).ne')).symm
  apply mul_pos (Real.exp_pos _)
  apply sub_pos.mpr
  let u := v / l
  have hu : 0 < u := div_pos hv hl
  have hu' : u < 1 := (div_lt_one hl).mpr hvl
  have hconv (x : ℝ) : gaussian v x ≤ (1-u) + u * gaussian l x := by
    have hc := convexOn_exp.2 (mem_univ 0) (mem_univ (l * x)) (sub_pos.mpr hu').le
      hu.le (sub_add_cancel 1 u)
    have hux : u * (l * x) = v * x := by
      rw [← mul_assoc, div_mul_cancel₀ _ hl.ne']
    simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, hux, gaussian] using hc
  calc
    balance s v ≤ 2 * s * (((1-u) + u * gaussian l (s+s^2)) +
        ((1-u) + u * gaussian l (s+2*s^2-1))) :=
      mul_le_mul_of_nonneg_left (add_le_add (hconv _) (hconv _)) (by positivity)
    _ = (1-u) * (4*s) + u * balance s l := by unfold balance; ring
    _ < (1-u) * 1 + u * balance s l :=
      add_lt_add_left (mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hu')) _
    _ = 1 := by rw [he]; ring

/-- Fix the desired depth and apply the intermediate value theorem in the
exponent. This avoids having to select a continuous family of minimizers. -/
private lemma root_above (hl : 0 < l) (hr : radial s l = 0) (ha : a ∈ Ioo 0 s) :
    ∃ v > l, radial a v = 0 := by
  have ha₀ := ha.1
  have hstart : 0 < radial a l := hr ▸ radial_anti hl ha₀.le ha.2
  obtain ⟨w, hw⟩ := exists_gt (max l (1 / (2*a*(a + a^2))))
  obtain ⟨hlw, hw'⟩ := max_lt_iff.mp hw
  have hstop : radial a w < 0 := by
    rw [radial_balance]
    apply mul_neg_of_pos_of_neg (Real.exp_pos _)
    apply sub_neg.mpr
    have hlarge := (div_lt_iff₀ (by positivity : 0 < 2*a*(a + a^2))).mp hw'
    have hg : w * (a + a^2) < gaussian w (a + a^2) + gaussian w (a + 2*a^2-1) := by
      unfold gaussian
      linarith [Real.add_one_le_exp (w * (a + a^2)), Real.exp_pos (w * (a + 2*a^2-1))]
    calc
      1 < w * (2*a*(a + a^2)) := hlarge
      _ = 2*a * (w * (a + a^2)) := by ring
      _ < balance a w := mul_lt_mul_of_pos_left hg (by positivity)
  have hc : Continuous (radial a) := by unfold radial gaussian; fun_prop
  obtain ⟨v, hv, he⟩ := intermediate_value_Ioo' hlw.le hc.continuousOn ⟨hstop, hstart⟩
  exact ⟨v, hv.1, he⟩

private lemma unique_of_forall {p : Param}
    (h : ∀ q, isMinOn (gaussian v) domain q → q = p) :
    uniqueMinOn (gaussian v) domain p := by
  obtain ⟨q, hq⟩ := min_exists v
  intro r
  exact ⟨h r, fun he => (he.trans (h q hq).symm).symm ▸ hq⟩

private lemma phase_below (cand : Candidates s) (hs : 0 < s) (hs' : s < 1/4)
    (hr : radial s l = 0) (hv : v ∈ Ioo 0 l) :
    uniqueMinOn (gaussian v) domain endpoint := by
  apply unique_of_forall
  intro q hq
  rcases cand v hv.1 q hq with he | ⟨x, hx, _, hx₀⟩
  · exact he
  have hp := radial_below hs hs' hv.1 hv.2 hr
  have hle : radial s v ≤ radial x v := by
    rcases hx.2.eq_or_lt with he | hlt
    · rw [he]
    · exact (radial_anti hv.1 hx.1.le hlt).le
  exact ((hp.trans_le hle).ne' hx₀).elim

private lemma phase_critical (cand : Candidates s) (hs : 0 < s) (hs' : s < 1/4)
    (hl : 0 < l) (hr : radial s l = 0) (hgap : gap l (square s) = 0) :
    ∀ q, isMinOn (gaussian l) domain q ↔ q = endpoint ∨ q = square s := by
  have classify : ∀ q, isMinOn (gaussian l) domain q → q = endpoint ∨ q = square s := by
    intro q hq
    rcases cand l hl q hq with he | ⟨x, hx, he, hxr⟩
    · exact .inl he
    · exact .inr (he.trans (congrArg square (root_unique hl hx.1 hs hxr hr)))
  have tie : familyEnergy (gaussian l) (square s) = familyEnergy (gaussian l) endpoint :=
    sub_eq_zero.mp hgap
  obtain ⟨p, hp⟩ := min_exists l
  have heq : familyEnergy (gaussian l) endpoint = familyEnergy (gaussian l) p := by
    rcases classify p hp with rfl | rfl
    · rfl
    · exact tie.symm
  intro q
  refine ⟨classify q, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨endpoint_mem, fun r hr => heq.le.trans (hp.2 r hr)⟩
  · exact ⟨⟨hs.le, le_rfl, by change s ≤ 1/2; linarith⟩,
      fun r hr => (tie.trans heq).le.trans (hp.2 r hr)⟩

/-- Compare the fixed critical square up to the diagonal critical index.
Beyond it RadialTheory already gives a competitor below the endpoint. -/
private lemma improves (hc : squareCritical s l) (hd : diagonalCritical t m)
    (cal : SquareCalibration s l) (tail : ∀ v > m, ∃ p ∈ domain, gap v p < 0)
    (hv : l < v) : ∃ p ∈ domain, gap v p < 0 := by
  rcases lt_or_ge m v with h | h
  · exact tail v h
  obtain ⟨⟨hs, hs'⟩, ⟨hl, _⟩, _, hgap⟩ := hc
  obtain ⟨_, _, _, _, _, hder⟩ := cal
  have hm := hd.2.1.2
  have hanti : StrictAntiOn (fun r => gap r (square s)) (Icc l v) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · unfold gap energyAt familyEnergy depthEnergy gaussian
      fun_prop
    · intro x hx
      obtain ⟨hx₁, hx₂⟩ := interior_subset hx
      exact hder x ⟨by linarith, by linarith⟩
  have hlt := hanti (left_mem_Icc.mpr hv.le) (right_mem_Icc.mpr hv.le) hv
  exact ⟨square s, ⟨by change 0 ≤ s; linarith, le_rfl, by change s ≤ 1/2; linarith⟩,
    hlt.trans_eq hgap⟩

private lemma phase_above (cand : Candidates s) (hs : 0 < s) (hs' : s < 1/4)
    (hl : 0 < l) (hr : radial s l = 0) (hv : l < v)
    (hbetter : ∃ p ∈ domain, gap v p < 0) :
    ∃ x ∈ Ioo 0 s, radial x v = 0 ∧ uniqueMinOn (gaussian v) domain (square x) := by
  have hv₀ := hl.trans hv
  have classify : ∀ q, isMinOn (gaussian v) domain q →
      ∃ x ∈ Ioo 0 s, q = square x ∧ radial x v = 0 := by
    intro q hq
    rcases cand v hv₀ q hq with rfl | ⟨x, hx, he, hxr⟩
    · obtain ⟨p, hp, hlt⟩ := hbetter
      exact ((hq.2 p hp).not_gt (sub_neg.mp hlt)).elim
    · refine ⟨x, ⟨hx.1, hx.2.lt_of_ne ?_⟩, he, hxr⟩
      intro hxs
      subst x
      exact (radial_below hs hs' hl hv hxr).ne' hr
  obtain ⟨p, hp⟩ := min_exists v
  obtain ⟨x, hx, _, hxr⟩ := classify p hp
  refine ⟨x, hx, hxr, unique_of_forall ?_⟩
  intro q hq
  obtain ⟨y, hy, he, hyr⟩ := classify q hq
  exact he.trans (congrArg square (root_unique hv₀ hy.1 hx.1 hyr hxr))

private lemma phase (cand : Candidates s) (hc : squareCritical s l)
    (hd : diagonalCritical t m) (cal : SquareCalibration s l)
    (tail : ∀ v > m, ∃ p ∈ domain, gap v p < 0) : GaussianFamilyPhase s l := by
  have hs : 0 < s := by linarith [hc.1.1]
  have hs' : s < 1/4 := by linarith [hc.1.2]
  have hl : 0 < l := by linarith [hc.2.1.1]
  have hr := hc.2.2.1
  have above (v : ℝ) (hv : l < v) :=
    phase_above cand hs hs' hl hr hv (improves hc hd cal tail hv)
  refine ⟨fun _ hv => phase_below cand hs hs' hr hv,
    phase_critical cand hs hs' hl hr hc.2.2.2, ?_, ?_⟩
  · intro v hv
    obtain ⟨x, hx, _, huniq⟩ := above v hv
    exact ⟨x, hx, huniq⟩
  · intro a ha
    obtain ⟨v, hv, hroot⟩ := root_above hl hr ha
    obtain ⟨x, hx, hxr, huniq⟩ := above v hv
    exact ⟨v, hv, (root_unique (hl.trans hv) hx.1 ha.1 hxr hroot) ▸ huniq⟩

private lemma Curve.witnesses (C : Curve t A L) (red : SphericalReduction)
    (build : OffDiagonalGaussianConstruction) (hl : 0 < l) (ph : GaussianFamilyPhase s l) :
    DomainWitnesses s l t A := by
  have hV := positive_single hl
  have hm : ∀ p, isMinOn (pullbackPotential (distanceGaussian l)) domain p ↔
      p = endpoint ∨ p = square s := by
    rw [pull_single]
    exact ph.2.1
  have hend := (hm endpoint).mpr (.inl rfl)
  have hsq := (hm (square s)).mpr (.inr rfl)
  have single (x : ℝ) (hx : x ∈ Ioo 0 s) :
      square x ∈ realizable ∧ hasOneGaussianRealization (square x) := by
    obtain ⟨v, hv, hu⟩ := ph.2.2.2 x hx
    have hv₀ := hl.trans hv
    have hW := positive_single hv₀
    rw [← pull_single] at hu
    exact ⟨realize red hW ((hu _).mpr rfl), v, hv₀, hW, class_of_unique red hW hu⟩
  refine ⟨realize red hV hend, ⟨hV, ?_⟩, ?_, fun x hx => (single x hx).2, C.realize_two red build⟩
  · intro X hx
    constructor
    · intro hX
      obtain ⟨p, hp, hc⟩ := (red _ hV).2 X hx hX
      rcases (hm p).mp hp with rfl | rfl
      · exact .inl hc
      · exact .inr hc
    · rintro (hc | hc)
      · exact congruent_min red hV hend hx hc
      · exact congruent_min red hV hsq hx hc
  · intro x hx
    rcases hx.2.eq_or_lt with rfl | hlt
    · exact realize red hV hsq
    · exact (single x ⟨hx.1, hlt⟩).1

end A13

theorem a13 : a13Spec := by
  intro red repr stat _axis soft rad build cal s l t m A L lT hc hd curve sep large strip
  obtain ⟨inside, lower, tail⟩ := rad t m A L lT hd curve sep
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, bounds⟩ := curve
  have C : A13.Curve t A L :=
    ⟨by linarith [hd.1.2], fun b hb => (bounds b hb).1, sep, inside, lower⟩
  have coex := C.exclusion red repr stat large strip
  have cand := C.candidates red stat soft large coex
  have ph := A13.phase cand hc hd (cal s l hc) tail
  exact ⟨ph, coex, C.witnesses red build (by linarith [hc.2.1.1]) ph⟩

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain
