import FivePointMonotone.TaskStatements.PhaseDiagram.Phases
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set Filter Topology
open scoped ContDiff
open FivePointMonotone.Foundation FivePointMonotone.PhaseDiagram.Phases

namespace FivePointMonotone.Solutions.PhaseDiagram.N

noncomputable section

namespace N14

variable {n : ℕ}

/-! Analytic dependence of regional minima on the weights. -/

private abbrev Params (n : ℕ) := Weights n × DepthPair

private def energy (s : Scales n) (x : Params n) : ℝ := energyAt s x.1 x.2

private lemma analytic_mixture (s : Scales n) {x : Params n}
    {t : Params n → ℝ} (ht : AnalyticAt ℝ t x) :
    AnalyticAt ℝ (fun z => mixture s z.1 (t z)) x := by
  have he (k : ℝ) : AnalyticAt ℝ (fun z => Real.exp (k * t z)) x :=
    ((analyticAt_const (v := k)).mul ht).rexp'
  have hc (i : Index n) : AnalyticAt ℝ (fun z : Params n => coefficient z.1 i) x := by
    by_cases hi : 0 < i.val
    · simp only [coefficient, hi, ↓reduceDIte]
      let L : Weights n →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨i.val - 1, by omega⟩
      exact (L.analyticAt x.1).comp analyticAt_fst
    · simp only [coefficient, hi, ↓reduceDIte]
      exact analyticAt_const
  unfold mixture
  exact ((he _).add (Finset.analyticAt_fun_sum _ fun i _ => he (low s i))).add
    (Finset.analyticAt_fun_sum _ fun i _ => (hc i).mul (he (high s i)))

private lemma analytic_energy (s : Scales n) (x : Params n) : AnalyticAt ℝ (energy s) x := by
  have ha : AnalyticAt ℝ (fun z : Params n => z.2.1) x := analyticAt_fst.comp analyticAt_snd
  have hb : AnalyticAt ℝ (fun z : Params n => z.2.2) x := analyticAt_snd.comp analyticAt_snd
  have h (t : Params n → ℝ) (ht : AnalyticAt ℝ t x) := analytic_mixture s ht
  unfold energy energyAt familyEnergy depthEnergy
  exact ((((analyticAt_const.mul (h _ ha.neg)).add
    (analyticAt_const.mul (h _ hb.neg))).add
      (analyticAt_const.mul (h _ (ha.mul hb)))).add
        (h _ ((analyticAt_const.mul (ha.pow 2)).sub analyticAt_const))).add
          (h _ ((analyticAt_const.mul (hb.pow 2)).sub analyticAt_const))

private lemma partialA_eq {F : Params n → ℝ} {c : Weights n} {q : DepthPair}
    (h : AnalyticAt ℝ F (c, q)) :
    partialA (fun z => F (c, z)) q = fderiv ℝ F (c, q) (0, 1, 0) := by
  have hd : HasDerivAt (fun a => (c, a, q.2)) (0, 1, 0) q.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt q.1 hd).deriv

private lemma partialB_eq {F : Params n → ℝ} {c : Weights n} {q : DepthPair}
    (h : AnalyticAt ℝ F (c, q)) :
    partialB (fun z => F (c, z)) q = fderiv ℝ F (c, q) (0, 0, 1) := by
  have hd : HasDerivAt (fun b => (c, q.1, b)) (0, 0, 1) q.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt q.2 hd).deriv

/-- Differentiate the joint energy along a pure depth variation. -/
private def vertical (s : Scales n) (v : DepthPair) (x : Params n) : ℝ :=
  fderiv ℝ (energy s) x (0, v)

private lemma analytic_vertical (s : Scales n) (v : DepthPair) (x : Params n) :
    AnalyticAt ℝ (vertical s v) x := by
  let L := ContinuousLinearMap.apply ℝ ℝ ((0, v) : Params n)
  exact (L.analyticAt _).comp (analytic_energy s x).fderiv

private lemma vertical_deriv (s : Scales n) (v : DepthPair) (x d : Params n) :
    fderiv ℝ (vertical s v) x d = fderiv ℝ (fderiv ℝ (energy s)) x d (0, v) := by
  let L := ContinuousLinearMap.apply ℝ ℝ ((0, v) : Params n)
  exact DFunLike.congr_fun (L.hasFDerivAt.comp x
    (analytic_energy s x).fderiv.differentiableAt.hasFDerivAt).fderiv d

private def grad (s : Scales n) (x : Params n) : DepthPair :=
  (vertical s (1, 0) x, vertical s (0, 1) x)

private lemma analytic_grad (s : Scales n) (x : Params n) : AnalyticAt ℝ (grad s) x :=
  (analytic_vertical s (1, 0) x).prod (analytic_vertical s (0, 1) x)

private lemma grad_deriv (s : Scales n) (x d : Params n) :
    fderiv ℝ (grad s) x d =
      (fderiv ℝ (vertical s (1, 0)) x d, fderiv ℝ (vertical s (0, 1)) x d) := by
  exact DFunLike.congr_fun ((analytic_vertical s (1, 0) x).differentiableAt.hasFDerivAt.prodMk
    (analytic_vertical s (0, 1) x).differentiableAt.hasFDerivAt).fderiv d

private lemma partials (s : Scales n) (c : Weights n) :
    partialA (energyAt s c) = (fun q => vertical s (1, 0) (c, q)) ∧
    partialB (energyAt s c) = (fun q => vertical s (0, 1) (c, q)) :=
  ⟨funext fun q => partialA_eq (analytic_energy s (c, q)),
    funext fun q => partialB_eq (analytic_energy s (c, q))⟩

/-- The positive definite quadratic form in the statement is the quadratic
form of the vertical differential. Symmetry identifies the two mixed terms. -/
private lemma grad_invertible {s : Scales n} {c : Weights n} {q : DepthPair}
    (hpos : PositiveHessian (energyAt s c) q) :
    (fderiv ℝ (grad s) (c, q) ∘L ContinuousLinearMap.inr ℝ (Weights n) DepthPair).IsInvertible := by
  let L := fderiv ℝ (grad s) (c, q) ∘L ContinuousLinearMap.inr ℝ (Weights n) DepthPair
  have hL (v : DepthPair) : L v =
      (fderiv ℝ (vertical s (1, 0)) (c, q) (0, v),
       fderiv ℝ (vertical s (0, 1)) (c, q) (0, v)) :=
    grad_deriv s (c, q) (0, v)
  have hsym : (L (1, 0)).2 = (L (0, 1)).1 := by
    rw [hL, hL]
    simp only [vertical_deriv]
    exact (analytic_energy s (c, q)).contDiffAt.isSymmSndFDerivAt_of_omega.eq _ _
  have hk : L.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨u, v⟩ h
    change L (u, v) = 0 at h
    by_contra hne
    have hp := hpos u v hne
    rw [(partials s c).1, (partials s c).2,
      partialA_eq (analytic_vertical s (1, 0) (c, q)),
      partialB_eq (analytic_vertical s (1, 0) (c, q)),
      partialB_eq (analytic_vertical s (0, 1) (c, q))] at hp
    have hquad : 0 < (L (1, 0)).1 * u ^ 2 + 2 * (L (0, 1)).1 * u * v + (L (0, 1)).2 * v ^ 2 := by
      rw [hL, hL]
      exact hp
    rw [show (u, v) = u • ((1, 0) : DepthPair) + v • ((0, 1) : DepthPair) by
      ext <;> simp, map_add, map_smul, map_smul] at h
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero, hsym] at ha hb
    apply hquad.ne'
    linear_combination u * ha + v * hb
  have hr : L.toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk))
  exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

/-- The graph of a regional minimizer is an intersection of closed energy
inequalities with values in a fixed compact region. -/
private lemma continuous_minimizer {s : Scales n} {p : Weights n → Index n → DepthPair}
    (hp : RegionFamily s p) (i : Index n) (hk : IsCompact (region s i)) :
    ContinuousOn (fun c => p c i) (weightBox n) := by
  let f : weightBox n → region s i := fun c => ⟨p c i, ((hp _ c.property).1 i).1.1⟩
  let _ : CompactSpace (region s i) := isCompact_iff_compactSpace.mp hk
  have hE : Continuous (energy s) := continuous_iff_continuousAt.mpr fun x =>
    (analytic_energy s x).continuousAt
  have hc : Continuous f := by
    apply continuous_of_isClosed_graph
    have heq : Function.graph f =
        {z : weightBox n × region s i | ∀ y ∈ region s i,
          energyAt s z.1.val z.2.val ≤ energyAt s z.1.val y} := by
      ext ⟨c, q⟩
      change f c = q ↔ ∀ y ∈ region s i, energyAt s c.val q.val ≤ energyAt s c.val y
      constructor
      · rintro rfl
        exact ((hp _ c.property).1 i).1.2
      · intro h
        exact Subtype.ext (((hp _ c.property).1 i).2.1 _ ⟨q.property, h⟩).symm
    rw [heq]
    simp only [ofPred_forall]
    refine isClosed_iInter fun y => isClosed_iInter fun _ => ?_
    have hw : Continuous (fun z : weightBox n × region s i => z.1.val) := continuous_fst.subtype_val
    have hq : Continuous (fun z : weightBox n × region s i => z.2.val) := continuous_snd.subtype_val
    have h1 : Continuous fun z : weightBox n × region s i => energy s (z.1.val, z.2.val) :=
      hE.comp (hw.prodMk hq)
    have h2 : Continuous fun z : weightBox n × region s i => energy s (z.1.val, y) :=
      hE.comp (hw.prodMk (continuous_const (y := y)))
    exact isClosed_le h1 h2
  exact continuousOn_iff_continuous_domRestrict.mpr hc.subtype_val

/-- The selected minimum is continuous, hence sufficiently near the center it
lies in the uniqueness neighborhood of the analytic implicit function. -/
private lemma analytic_minimizer {s : Scales n} {p : Weights n → Index n → DepthPair}
    {center : Weights n} (hmem : center ∈ interior (weightBox n)) (hp : RegionFamily s p)
    (hreg : RegionEstimate s center)
    (hstat : ∀ c ∈ weightBox n, StationaryLocation s c) (i : Index n) :
    AnalyticAt ℝ (fun c => p c i) center := by
  have hc := interior_subset hmem
  have hn : weightBox n ∈ 𝓝 center := mem_interior_iff_mem_nhds.mp hmem
  have hgrad (c) (h : c ∈ weightBox n) : grad s (c, p c i) = 0 := by
    obtain ⟨_, _, _, _, ha, hb, _⟩ := hstat c h i (p c i) ((hp c h).1 i).1
    rw [(partials s c).1] at ha
    rw [(partials s c).2] at hb
    exact Prod.ext ha hb
  have hdiff : ContDiffAt ℝ ω (grad s) (center, p center i) :=
    (analytic_grad s _).contDiffAt
  have hw : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi := grad_invertible ((hp center hc).1 i).2.2.2.1
  have hcont : ContinuousAt (fun c => (c, p c i)) center :=
    continuousAt_id.prodMk ((continuous_minimizer hp i (hreg.1 i).1).continuousAt hn)
  apply (hdiff.contDiffAt_implicitFunction hw hi).analyticAt.congr
  filter_upwards [hcont.tendsto.eventually (hdiff.eventually_apply_eq_iff_implicitFunction hw hi),
    hn] with c h hbox
  exact h.mp ((hgrad c hbox).trans (hgrad center hc).symm)

private lemma analytic_gaps {s : Scales n} {p : Weights n → Index n → DepthPair}
    {center : Weights n} (hmem : center ∈ interior (weightBox n)) (hp : RegionFamily s p)
    (hreg : RegionEstimate s center) (hstat : ∀ c ∈ weightBox n, StationaryLocation s c) :
    AnalyticAt ℝ (energyGaps s p) center := by
  have hm (i : Index n) : AnalyticAt ℝ (fun c => energy s (c, p c i)) center :=
    (analytic_energy s (center, p center i)).comp₂ (f := id) (g := fun c => p c i)
      analyticAt_id (analytic_minimizer hmem hp hreg hstat i)
  unfold energyGaps
  exact AnalyticAt.pi (f := fun (i : Fin n) (c : Weights n) =>
    minimumValue s p c i.castSucc - minimumValue s p c i.succ)
    fun i => (hm i.castSucc).sub (hm i.succ)

/-! Relative energies, independent equalities, and exact sets of lowest regions. -/

private def diffs (h : Index n → ℝ) (i : Fin n) : ℝ := h i.castSucc - h i.succ

private lemma relative_step (z : Weights n) (i : Fin n) :
    relativeToLast z i.castSucc = z i + relativeToLast z i.succ := by
  have h : z i = ∑ j : Fin n, if j = i then z j else (0 : ℝ) := by simp
  unfold relativeToLast
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.val_castSucc, Fin.val_succ]
  rcases lt_trichotomy j.val i.val with hj | hj | hj
  · simp [show j ≠ i by omega, show ¬i.val ≤ j.val by omega, show ¬i.val + 1 ≤ j.val by omega]
  · have := Fin.ext hj
    subst j
    simp
  · simp [show j ≠ i by omega, hj.le, show i.val + 1 ≤ j.val by omega]

private lemma relative_diffs (h : Index n → ℝ) (i : Index n) :
    relativeToLast (diffs h) i = h i - h (Fin.last n) := by
  induction i using Fin.reverseInduction with
  | last =>
    simp only [sub_self, relativeToLast, Fin.val_last]
    exact Finset.sum_eq_zero fun j _ => by simp [not_le.mpr j.isLt]
  | cast i ih =>
    rw [relative_step, ih, diffs]
    ring

private def relativeForm (i : Index n) : Weights n →ₗ[ℝ] ℝ where
  toFun z := relativeToLast z i
  map_add' x y := by
    unfold relativeToLast
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split <;> simp
  map_smul' a x := by
    simp only [relativeToLast, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by split <;> simp

private lemma diff_form (i j : Index n) (h : Index n → ℝ) :
    (relativeForm i - relativeForm j) (diffs h) = h i - h j := by
  change relativeToLast (diffs h) i - relativeToLast (diffs h) j = _
  rw [relative_diffs, relative_diffs]
  ring

/-- Test a putative relation on the successive differences of an indicator. -/
private lemma diff_independent {m : ℕ} (i₀ : Index n) (e : Fin m → Index n)
    (hinj : Function.Injective e) (hne : ∀ j, e j ≠ i₀) :
    LinearIndependent ℝ (fun j => relativeForm (e j) - relativeForm i₀) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  let h (i : Index n) : ℝ := if i = e j then 1 else 0
  have he := congrArg (fun L : Weights n →ₗ[ℝ] ℝ => L (diffs h)) ha
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, diff_form, LinearMap.zero_apply] at he
  simpa [h, (hne j).symm, hinj.eq_iff, smul_eq_mul] using he

private lemma minima_iff (h : Index n → ℝ) (I : Finset (Index n)) {i₀ : Index n}
    (hi₀ : i₀ ∈ I) :
    (∀ i, i ∈ I ↔ ∀ j, h i ≤ h j) ↔
      (∀ i ∈ I, h i = h i₀) ∧ ∀ j ∉ I, h i₀ < h j := by
  constructor
  · intro hm
    refine ⟨fun i hi => le_antisymm ((hm i).mp hi i₀) ((hm i₀).mp hi₀ i), fun j hj => ?_⟩
    exact lt_of_not_ge fun hji => hj ((hm j).mpr fun k => hji.trans ((hm i₀).mp hi₀ k))
  · rintro ⟨hEq, hLt⟩ i
    constructor
    · intro hi j
      rw [hEq _ hi]
      by_cases hj : j ∈ I
      · exact (hEq _ hj).symm.le
      · exact (hLt _ hj).le
    · intro hle
      by_contra hi
      exact (hLt _ hi).not_ge (hle i₀)

private lemma lowest_iff {s : Scales n} {p : Weights n → Index n → DepthPair}
    (c : Weights n) {I : Finset (Index n)} {i₀ : Index n} (hi₀ : i₀ ∈ I)
    (e : Fin (I.card - 1) ≃ ↥(I.erase i₀)) :
    LowestRegions s p c I ↔
      (∀ j, (relativeForm (e j).1 - relativeForm i₀) (energyGaps s p c) = 0) ∧
      ∀ h ∉ I, relativeToLast (energyGaps s p c) i₀ < relativeToLast (energyGaps s p c) h := by
  let f := minimumValue s p c
  change (∀ i, i ∈ I ↔ ∀ j, f i ≤ f j) ↔
      (∀ j, (relativeForm (e j).1 - relativeForm i₀) (diffs f) = 0) ∧
      ∀ h ∉ I, relativeToLast (diffs f) i₀ < relativeToLast (diffs f) h
  simp only [minima_iff f I hi₀, diff_form, sub_eq_zero, relative_diffs, sub_lt_sub_iff_right]
  apply and_congr_left'
  constructor
  · exact fun h j => h _ (Finset.mem_erase.mp (e j).2).2
  · intro h i hi
    by_cases he : i = i₀
    · rw [he]
    let w : ↥(I.erase i₀) := ⟨i, Finset.mem_erase.mpr ⟨he, hi⟩⟩
    simpa [w] using h (e.symm w)

/-- Assign energy zero on the chosen set and a small positive energy outside.
Take adjacent differences before pulling back by the local inverse. -/
private lemma nearby_lowest {s : Scales n} {p : Weights n → Index n → DepthPair}
    {center : Weights n} {U W : Set (Weights n)} {inv : Weights n → Weights n}
    (hW : IsOpen W) (h0 : (0 : Weights n) ∈ W)
    (hm : MapsTo inv W U) (hr : RightInvOn inv (energyGaps s p) W)
    (hc : ContinuousAt inv 0) (hcenter : inv 0 = center)
    (I : Finset (Index n)) {i₀ : Index n} (hi₀ : i₀ ∈ I) (ε : ℝ) (hε : 0 < ε) :
    ∃ c ∈ U, ‖c - center‖ < ε ∧ LowestRegions s p c I := by
  let f (t : ℝ) (i : Index n) : ℝ := if i ∈ I then 0 else t
  let z (t : ℝ) := diffs (f t)
  have hz : Continuous z := by
    have hf (i : Index n) : Continuous (fun t => f t i) := by
      by_cases hi : i ∈ I <;> simp [f, hi] <;> fun_prop
    exact continuous_pi fun i => (hf i.castSucc).sub (hf i.succ)
  have hz0 : z 0 = 0 := by ext i; simp [z, diffs, f]
  have ht : Tendsto z (𝓝[>] 0) (𝓝 0) := hz0 ▸ (hz.continuousWithinAt.tendsto)
  have hnear : Tendsto (inv ∘ z) (𝓝[>] 0) (𝓝 center) := hcenter ▸ hc.tendsto.comp ht
  obtain ⟨t, ht0, htz, hdist⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from
    self_mem_nhdsWithin).and ((ht.eventually (hW.eventually_mem h0)).and
      (Metric.tendsto_nhds.mp hnear ε hε))).exists
  refine ⟨inv (z t), hm htz, by simpa only [Function.comp_apply, dist_eq_norm] using hdist, ?_⟩
  obtain ⟨e⟩ : Nonempty (Fin (I.card - 1) ≃ ↥(I.erase i₀)) :=
    ⟨(Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans
      (Finset.card_erase_of_mem hi₀))).symm⟩
  rw [lowest_iff _ hi₀ e, hr htz]
  unfold z
  simp only [diff_form, relative_diffs, sub_lt_sub_iff_right]
  constructor
  · intro j
    simp [f, hi₀, (Finset.mem_erase.mp (e j).2).2]
  · intro j hj
    simpa [f, hi₀, hj] using ht0

/-- An analytic coordinate chart at the balanced point realizes every nonempty
set of minimizing indices, cut out by the expected number of independent ties. -/
private lemma chart_strata {s : Scales n} {p : Weights n → Index n → DepthPair}
    {center : Weights n} (hbal : Balanced s p center)
    (U W : Set (Weights n)) (inv : Weights n → Weights n)
    (hU : IsOpen U) (hW : IsOpen W) (hc : center ∈ U) (h0 : (0 : Weights n) ∈ W)
    (hsub : U ⊆ weightBox n) (hf : MapsTo (energyGaps s p) U W) (hm : MapsTo inv W U)
    (hl : LeftInvOn inv (energyGaps s p) U) (hr : RightInvOn inv (energyGaps s p) W)
    (hG : AnalyticOnNhd ℝ (energyGaps s p) U) (hi : AnalyticOnNhd ℝ inv W) :
    LocalCoordinates s p center := by
  refine ⟨U, W, inv, hU, hW, hc, h0, hsub, hf, hm, hl, hr, hG, hi, ?_⟩
  intro I hI
  obtain ⟨i₀, hi₀⟩ := hI
  let e : Fin (I.card - 1) ≃ ↥(I.erase i₀) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (Finset.card_erase_of_mem hi₀))).symm
  have hcenter : inv 0 = center := by
    have hzero : energyGaps s p center = 0 := funext hbal.2
    simpa [hzero] using hl hc
  refine ⟨i₀, hi₀, fun j => relativeForm (e j).1 - relativeForm i₀, ?_,
    fun c _ => lowest_iff c hi₀ e, nearby_lowest hW h0 hm hr (hi 0 h0).continuousAt hcenter I hi₀⟩
  exact diff_independent i₀ (fun j => (e j).1)
    (Subtype.val_injective.comp e.injective) fun j => (Finset.mem_erase.mp (e j).2).1

/-! The finite-increment bound gives an analytic chart near the balanced weight. -/

/-- The finite-increment estimate bounds the derivative error directly, so no
formula for the derivative of the selected minimizers is needed. -/
private lemma gap_isomorphism {s : Scales n} {p : Weights n → Index n → DepthPair}
    {center : Weights n} (hmem : center ∈ interior (weightBox n)) (hsc : ScaleEstimates s center)
    (hd : WeightDifference s p) (han : AnalyticAt ℝ (energyGaps s p) center) :
    ∃ e : Weights n ≃L[ℝ] Weights n,
      fderiv ℝ (energyGaps s p) center = (e : Weights n →L[ℝ] Weights n) := by
  obtain ⟨_, _, _, _, _, _, hD, hδ, _⟩ := hsc
  have hn : (n : ℝ) ≤ s.r := by linarith [s.rCount, Nat.cast_nonneg (α := ℝ) n]
  have hsmall : 2 * n * slopeError s < 2 := by
    have hle : (n : ℝ) * slopeError s ≤ upperError s := by
      calc
        _ ≤ s.r * slopeError s := mul_le_mul_of_nonneg_right hn hδ.le
        _ = upperError s := by
          unfold slopeError upperError
          rw [← mul_div_assoc, ← pow_succ']
    linarith
  let L := fderiv ℝ (energyGaps s p) center
  have hnorm : ‖L - (2 : ℝ) • ContinuousLinearMap.id ℝ (Weights n)‖ ≤ 2 * n * slopeError s := by
    apply (han.differentiableAt.hasFDerivAt.sub
      ((hasFDerivAt_id (𝕜 := ℝ) center).const_smul (2 : ℝ))).le_of_lip' (by positivity)
    filter_upwards [mem_interior_iff_mem_nhds.mp hmem] with d hdm
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    simp only [Pi.sub_apply, Pi.smul_apply, id_eq, smul_eq_mul, Real.norm_eq_abs]
    convert hd.2 center (interior_subset hmem) d hdm i using 2
    ring
  have hk : L.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change L x = 0 at hx
    by_contra hx'
    have h := (L - (2 : ℝ) • ContinuousLinearMap.id ℝ (Weights n)).le_of_opNorm_le hnorm x
    simp only [sub_apply, hx, smul_apply,
      ContinuousLinearMap.id_apply, zero_sub, norm_neg, norm_smul, Real.norm_ofNat] at h
    exact (mul_lt_mul_of_pos_right hsmall (norm_pos_iff.mpr hx')).not_ge h
  have hr : L.toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk))
  exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, (ContinuousLinearEquiv.coe_ofBijective _ _ _).symm⟩

private lemma coords_of_analytic {s : Scales n} {p : Weights n → Index n → DepthPair}
    {center : Weights n} (hbal : Balanced s p center) (hmem : center ∈ interior (weightBox n))
    (hsc : ScaleEstimates s center) (hd : WeightDifference s p)
    (han : AnalyticAt ℝ (energyGaps s p) center) : LocalCoordinates s p center := by
  obtain ⟨e, he⟩ := gap_isomorphism hmem hsc hd han
  have hs : HasStrictFDerivAt (energyGaps s p) (e : Weights n →L[ℝ] Weights n) center := by
    rw [← he]
    exact han.hasStrictFDerivAt
  let g := hs.toOpenPartialHomeomorph (energyGaps s p)
  have hx : center ∈ g.source := hs.mem_toOpenPartialHomeomorph_source
  have hgi : AnalyticAt ℝ g.symm (g center) := g.analyticAt_symm' hx han he
  have hbox : ∀ᶠ x in 𝓝 center, x ∈ weightBox n := mem_interior_iff_mem_nhds.mp hmem
  have hgood : ∀ᶠ x in 𝓝 center, x ∈ g.source ∧ x ∈ weightBox n ∧
      AnalyticAt ℝ g x ∧ AnalyticAt ℝ g.symm (g x) :=
    (g.open_source.eventually_mem hx).and (hbox.and (han.eventually_analyticAt.and
        (han.continuousAt.tendsto.eventually hgi.eventually_analyticAt)))
  obtain ⟨U, hU, hu, hcu⟩ := mem_nhds_iff.mp hgood
  have hsub : U ⊆ g.source := fun _ hx => (hU hx).1
  have hzero : g center = 0 := funext hbal.2
  refine chart_strata hbal U (g '' U) g.symm hu (g.isOpen_image_of_subset_source hu hsub)
    hcu ⟨center, hcu, hzero⟩ (fun _ ha => (hU ha).2.1) (fun x ha => ⟨x, ha, rfl⟩)
    ?_ (fun x ha => g.left_inv (hsub ha)) ?_ (fun x ha => (hU ha).2.2.1) ?_
  · rintro _ ⟨x, ha, rfl⟩
    exact (g.left_inv (hsub ha)).symm ▸ ha
  · rintro _ ⟨x, ha, rfl⟩
    exact g.right_inv (g.map_source (hsub ha))
  · rintro _ ⟨x, ha, rfl⟩
    exact (hU ha).2.2.2

end N14

open N14

/-- The adjacent energy differences form analytic local coordinates at coexistence.
Each nonempty set of lowest regions occurs arbitrarily close to the balanced point. -/
theorem n14 : n14Spec := by
  intro h06 h07 h08 h09 h10 h11 n s
  have hsc := h06 n s
  have hreg (c) (hc : c ∈ weightBox n) := h07 n s c hc (hsc c hc)
  have hstat (c) (hc : c ∈ weightBox n) := h08 n s c hc (hsc c hc) (hreg c hc)
  have hmin (c) (hc : c ∈ weightBox n) :=
    h09 n s c hc (hsc c hc) (hreg c hc) (hstat c hc)
  choose! p hp using hmin
  have hd := h10 n s p hsc hp
  obtain ⟨center, hbal, hmem, _⟩ := h11 n s p hsc hreg hp hd
  exact ⟨p, center, hp, hbal, coords_of_analytic hbal hmem (hsc center hbal.1) hd
    (analytic_gaps hmem hp (hreg center hbal.1) hstat)⟩

end

end FivePointMonotone.Solutions.PhaseDiagram.N
