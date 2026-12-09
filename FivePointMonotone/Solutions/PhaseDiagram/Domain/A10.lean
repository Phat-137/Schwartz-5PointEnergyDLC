import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Monotone.Union

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone.PhaseDiagram.Domain Set
open scoped Topology

noncomputable section

namespace A10

/-- A nonzero calibrated quotient ensures that both derivatives exist,
and makes the value and the derivative of the shifted support vanish. -/
private lemma calibrated_root (f g : ℝ → ℝ) (l c : ℝ)
    (hf : f l = 0) (hg : g l = 0) (hc : c ≠ 0)
    (hc' : c = -deriv f l / (l * deriv g l)) :
    let F := fun x => Real.exp x * (f x + c * x * g x)
    F l = 0 ∧ deriv F l = 0 := by
  have den : l * deriv g l ≠ 0 := by
    intro h
    exact hc (by rw [hc', h, div_zero])
  have df : deriv f l ≠ 0 := by
    intro h
    exact hc (by rw [hc', h, neg_zero, zero_div])
  have dg := right_ne_zero_of_mul den
  have hdf := (differentiableAt_of_deriv_ne_zero df).hasDerivAt
  have hdg := (differentiableAt_of_deriv_ne_zero dg).hasDerivAt
  have he := (Real.hasDerivAt_exp l).mul (hdf.add (((hasDerivAt_id' l).const_mul c).mul hdg))
  refine ⟨by simp [hf, hg], (he.congr_deriv ?_).deriv⟩
  simp only [Pi.add_apply, Pi.mul_apply, hf, hg, mul_zero, zero_add, add_zero]
  rw [mul_assoc c l, (eq_div_iff den).mp hc', add_neg_cancel, mul_zero]

/-- R16. Beyond the finite sign certificate every coefficient is positive. Replacing
the tail by ones and dividing by factorials therefore preserve all alternations. -/
private lemma local_support (hs : PowerSeriesSupport) (he : PolynomialExpansion)
    {p : Param} {l : ℝ} (hp : triangle p) (hr : boundaryRoot p l) (hsg : LocalArcSigns p l) :
    OnlyPositiveDoubleRootSupport
      (fun x => gap x p + boundaryBeta p l * x * kernel x p) l := by
  obtain ⟨hl, hk, hg⟩ := hr
  obtain ⟨_, hb, h₁, hsgn, htail⟩ := hsg
  let β := boundaryBeta p l
  let c := fun n => coeff n p β
  let head := fun n => if n = 0 then (0 : ℝ) else if n < 48 then c n else 1
  let r := fun n : ℕ => (if n < 48 then 1 else c n) / (n.factorial : ℝ)
  let a := fun n => head n * r n
  have hr (n : ℕ) : 0 < r n := by
    refine div_pos ?_ (by exact_mod_cast Nat.factorial_pos n)
    split
    · exact one_pos
    · exact htail n (by omega)
  have hn : ¬ MoreThanSignChanges a 2 := by
    rintro ⟨f, hf, hf'⟩
    refine hsgn ⟨f, hf, fun i => ?_⟩
    have ht := hf' i
    unfold a at ht
    rw [mul_mul_mul_comm] at ht
    exact neg_of_mul_neg_left ht (mul_pos (hr _) (hr _)).le
  let F := fun x => gap x p + β * x * kernel x p
  have hex (t : ℝ) : HasSum (fun n : ℕ => a n * t^n) (Real.exp t * F t) := by
    refine (he.1 p β t hp).congr_fun fun n => ?_
    symm
    change (if n = 0 then 0 else c n * t ^ n / n.factorial) = head n * r n * t ^ n
    dsimp only [head, r]
    split_ifs <;> ring
  have hz : a 0 = 0 := by simp [a, head]
  have ha : 0 < a 1 := mul_pos (by simpa [head, c, β] using h₁) (hr _)
  have hroot := calibrated_root (fun x => gap x p) (fun x => kernel x p) l β hg hk hb.ne' rfl
  have ht := hs _ a 1 l hex (fun i hi => by simpa [show i = 0 by omega] using hz)
    ha hn hl hroot.1 hroot.2
  intro t ht'
  obtain ⟨hge, heq⟩ := ht t ht'
  refine ⟨nonneg_of_mul_nonneg_right hge (Real.exp_pos t), ?_⟩
  simpa only [mul_eq_zero, (Real.exp_pos t).ne', false_or] using heq

/-- R15. On the low-product strip, a certified root must be to the left of the
critical depth. For small b use the diagonal support, otherwise the product bound. -/
private lemma depth_lt {s m a b l : ℝ} (hc : diagonalCritical s m)
    (hd : DiagonalStripSupport s m) (ha : 0 < a) (hab : a < b) (ha' : a ≤ 151/1000)
    (hz : z (a,b) < 33/1000) (hr : boundaryRoot (a,b) l) : a < s := by
  by_contra! hsa
  by_cases hb : b ≤ 23/100
  · have h := hd (a,b) hsa ha' hab hb l hr.1
    simp only [hr.2.1, hr.2.2, mul_zero, add_zero, lt_self_iff_false] at h
  · change a * b < 33/1000 at hz
    linarith only [hc.1.1, hsa, hz, mul_lt_mul_of_pos_left (lt_of_not_ge hb) ha]

/-- R17. The first coefficient changes by the interval length times the sum
of the two endpoint weights, which is positive even if the last weight is zero. -/
private lemma first_gain {a₀ a b β : ℝ} (ha : a₀ < a) (hB : 0 ≤ β - 2*(a-a₀)) :
    coeff 1 (a₀,b) β < coeff 1 (a,b) (β - 2*(a-a₀)) := by
  have hdiff : coeff 1 (a,b) (β - 2*(a-a₀)) - coeff 1 (a₀,b) β =
      (a-a₀) * (β + (β - 2*(a-a₀))) := by
    norm_num [coeff, shiftedMoment, momentAt, familyEnergy, Foundation.depthEnergy,
      endpoint, momentKernel, powerSum]
    ring
  exact sub_pos.mp (hdiff.symm ▸ mul_pos (sub_pos.mpr ha) (by linarith))

/-- While the weight remains nonnegative the certified derivative is
strictly positive on the whole segment for every order from two onwards. -/
private lemma coeff_gain {a₀ a b l : ℝ}
    (hsg : ExteriorArcSigns (a₀,b) l) (ha : a₀ < a) (hab : a < b) (hb : 0 < b)
    (hc : a ≤ 143675/1000000) (hz : a*b ≤ 33/1000)
    (hB : 0 ≤ boundaryBeta (a₀,b) l - 2*(a-a₀)) (n : ℕ) (hn : 1 ≤ n) :
    coeff n (a₀,b) (boundaryBeta (a₀,b) l) <
      coeff n (a,b) (boundaryBeta (a₀,b) l - 2*(a-a₀)) := by
  by_cases hn1 : n = 1
  · subst n
    exact first_gain ha hB
  let B := fun x => boundaryBeta (a₀,b) l - 2*(x-a₀)
  let F := fun x => coeff n (x,b) (B x)
  have hd : ∀ x ∈ Icc a₀ a, 0 < deriv F x := by
    intro x hx
    exact (hsg x hx.1 (hx.2.trans hab.le) (hx.2.trans hc)
      ((mul_le_mul_of_nonneg_right hx.2 hb.le).trans hz)).1 n (by omega)
        (by dsimp; linarith only [hB, hx.2])
  have hm : StrictMonoOn F (Icc a₀ a) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ (fun x hx => hd x (interior_subset hx))
    intro x hx
    exact (differentiableAt_of_deriv_ne_zero (hd x hx).ne').continuousAt.continuousWithinAt
  simpa only [F, B, sub_self, mul_zero, sub_zero] using
    hm (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) ha

/-- After the weight becomes negative the ordinary moment series alone
is positive. The seventh term supplies strictness. -/
private lemma moment_support (he : PolynomialExpansion) (hm : LowDegreeMoments)
    {p : Param} (hp : triangle p) (h : ∀ n : ℕ, 7 ≤ n → 0 < shiftedMoment n p) :
    ∀ x > 0, 0 < gap x p + 0 * x * kernel x p := by
  intro x hx
  have hs := he.1 p 0 x hp
  have hpos : 0 < Real.exp x * (gap x p + 0 * x * kernel x p) := by
    refine hasSum_lt (i := 7) ?_ ?_ hasSum_zero hs
    · intro n
      dsimp only
      split
      · exact le_rfl
      · have hn : 0 ≤ shiftedMoment n p := by
          by_cases h6 : n ≤ 6
          · exact hm p hp n (by omega) h6
          · exact (h n (by omega)).le
        simp only [coeff, zero_mul, add_zero]
        positivity
    · simp only [show (7 : ℕ) ≠ 0 by decide, ↓reduceIte, coeff, zero_mul, add_zero]
      have h7 := h 7 le_rfl
      positivity
  exact pos_of_mul_pos_right hpos (Real.exp_pos x).le

/-- Strict coefficient growth transfers the nonnegative support to
a strictly positive support at the exterior point. -/
private lemma improved_support (he : PolynomialExpansion) {p q : Param} {β B l : ℝ}
    (hp : triangle p) (hq : triangle q)
    (hs : OnlyPositiveDoubleRootSupport (fun x => gap x p + β * x * kernel x p) l)
    (hc : ∀ n : ℕ, 1 ≤ n → coeff n p β < coeff n q B) :
    ∀ x > 0, 0 < gap x q + B * x * kernel x q := by
  intro x hx
  have hlt : Real.exp x * (gap x p + β * x * kernel x p) <
      Real.exp x * (gap x q + B * x * kernel x q) := by
    refine hasSum_lt (i := 1) ?_ ?_ (he.1 p β x hp) (he.1 q B x hq)
    · intro n
      dsimp only
      split
      · exact le_rfl
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hc n (by omega)).le (by positivity)) (by positivity)
    · simpa only [one_ne_zero, ↓reduceIte, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
        using mul_lt_mul_of_pos_right (hc 1 le_rfl) hx
  exact (hs x hx).1.trans_lt (lt_of_mul_lt_mul_left hlt (Real.exp_pos x).le)

private lemma exterior_support (he : PolynomialExpansion) (hm : LowDegreeMoments)
    {s m a₀ b l : ℝ} (hc : diagonalCritical s m) (hp : triangle (a₀,b))
    (hs : OnlyPositiveDoubleRootSupport
      (fun x => gap x (a₀,b) + boundaryBeta (a₀,b) l * x * kernel x (a₀,b)) l)
    (hsg : ExteriorArcSigns (a₀,b) l) :
    ∀ a, a₀ < a → exteriorCandidate s (a,b) →
      ∃ β : ℝ, ∀ x > 0, 0 < gap x (a,b) + β * x * kernel x (a,b) := by
  rintro a ha ⟨h0, hab, hb, has, hz⟩
  change a * b < 33/1000 at hz
  change a < s at has
  have ha' : a ≤ 143675/1000000 := by linarith only [has, hc.1.2]
  have hq : triangle (a,b) := ⟨h0.le, hab.le, hb.le⟩
  rcases lt_or_ge (boundaryBeta (a₀,b) l - 2*(a-a₀)) 0 with hB | hB
  · exact ⟨0, moment_support he hm hq ((hsg a ha.le hab.le ha' hz.le).2 hB)⟩
  · exact ⟨_, improved_support he hp hq hs
      (coeff_gain hsg ha hab (h0.trans hab) ha' hz.le hB)⟩

/-- R18. The pointwise consequences needed to compare adjacent charts. -/
private structure ArcPoint (s a b l : ℝ) : Prop where
  candidate : boundaryCandidate s (a,b)
  root : boundaryRoot (a,b) l
  support : OnlyPositiveDoubleRootSupport
    (fun x => gap x (a,b) + boundaryBeta (a,b) l * x * kernel x (a,b)) l
  exterior : ∀ c, a < c → exteriorCandidate s (c,b) →
    ∃ β : ℝ, ∀ x > 0, 0 < gap x (c,b) + β * x * kernel x (c,b)

private structure Arc (s x y : ℝ) (A L : ℝ → ℝ) : Prop where
  continuousA : ContinuousOn A (Icc x y)
  continuousL : ContinuousOn L (Icc x y)
  increasing : StrictMonoOn L (Icc x y)
  point : ∀ b ∈ Icc x y, s < b → b < 1/2 → ArcPoint s (A b) b (L b)

private lemma prepare_arc (hs : PowerSeriesSupport) (he : PolynomialExpansion)
    (hm : LowDegreeMoments) {s m x y : ℝ} (hc : diagonalCritical s m)
    (hd : DiagonalStripSupport s m) {A L : ℝ → ℝ} (h : CertifiedArc s x y A L) :
    Arc s x y A L := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro b hb hsb hb'
  obtain ⟨⟨ha, hab, hu, ha', hz⟩, hr, hsg, hout⟩ := h.2.2.2 b hb hsb hb'
  have hp : triangle (A b,b) := ⟨ha.le, hab.le, hb'.le⟩
  have hsup := local_support hs he hp hr hsg
  exact ⟨⟨ha, hab, hu, depth_lt hc hd ha hab ha' hz hr, hz⟩, hr, hsup,
    exterior_support he hm hc hp hsup hout⟩

/-- The larger depth would have strictly positive support at its own root. -/
private lemma point_le {s a c b l k : ℝ} (hb : b < 1/2)
    (h₁ : ArcPoint s a b l) (h₂ : ArcPoint s c b k) : a ≤ c := by
  by_contra! hca
  obtain ⟨ha, hab, _, has, hz⟩ := h₁.candidate
  obtain ⟨β, hβ⟩ := h₂.exterior a hca ⟨ha, hab, hb, has, hz⟩
  have h := hβ l h₁.root.1
  simp only [h₁.root.2.1, h₁.root.2.2, mul_zero, add_zero, lt_self_iff_false] at h

private lemma agree (hsoft : SoftIndexTheory) {s a c b l k : ℝ} (hb : b < 1/2)
    (h₁ : ArcPoint s a b l) (h₂ : ArcPoint s c b k) : a = c ∧ l = k := by
  have heq := le_antisymm (point_le hb h₁ h₂) (point_le hb h₂ h₁)
  subst c
  obtain ⟨L, hL, _⟩ := hsoft
  obtain ⟨ha, hab, hu, _⟩ := h₁.candidate
  have huq := (hL (a,b) ⟨ha, hab, hu⟩).2.2.2.1
  exact ⟨rfl, ((huq l h₁.root.1).1.mp h₁.root.2.1).trans
    ((huq k h₂.root.1).1.mp h₂.root.2.1).symm⟩

/-- Glue on a common endpoint, retaining the chart values on both closed pieces. -/
private lemma splice {x y z : ℝ} {f g : ℝ → ℝ} (h : f y = g y) :
    ∃ F : ℝ → ℝ, EqOn F f (Icc x y) ∧ EqOn F g (Icc y z) := by
  refine ⟨fun b => if b ≤ y then f b else g b, fun _ hb => ite_eq_left hb.2, ?_⟩
  intro b hb
  rcases hb.1.eq_or_lt with rfl | hby
  · exact (ite_eq_left le_rfl).trans h
  · exact ite_eq_right (not_le.mpr hby)

private lemma combine (hsoft : SoftIndexTheory) {s x y z : ℝ} {A₁ L₁ A₂ L₂ : ℝ → ℝ}
    (hxy : x ≤ y) (hyz : y ≤ z) (hsy : s < y) (hy : y < 1/2)
    (h₁ : Arc s x y A₁ L₁) (h₂ : Arc s y z A₂ L₂) :
    ∃ A L, Arc s x z A L ∧ A x = A₁ x ∧ L x = L₁ x ∧ A z = A₂ z := by
  have heq := agree hsoft hy (h₁.point y (right_mem_Icc.mpr hxy) hsy hy)
    (h₂.point y (left_mem_Icc.mpr hyz) hsy hy)
  obtain ⟨A, ha₁, ha₂⟩ := splice (x := x) (z := z) heq.1
  obtain ⟨L, hl₁, hl₂⟩ := splice (x := x) (z := z) heq.2
  refine ⟨A, L, ?_, ha₁ (left_mem_Icc.mpr hxy), hl₁ (left_mem_Icc.mpr hxy),
    ha₂ (right_mem_Icc.mpr hyz)⟩
  constructor
  · rw [← Icc_union_Icc_eq_Icc hxy hyz]
    exact (h₁.continuousA.congr ha₁).union_of_isClosed (h₂.continuousA.congr ha₂)
      isClosed_Icc isClosed_Icc
  · rw [← Icc_union_Icc_eq_Icc hxy hyz]
    exact (h₁.continuousL.congr hl₁).union_of_isClosed (h₂.continuousL.congr hl₂)
      isClosed_Icc isClosed_Icc
  · rw [← Icc_union_Icc_eq_Icc hxy hyz]
    exact (h₁.increasing.congr hl₁.symm).union (h₂.increasing.congr hl₂.symm)
      (isGreatest_Icc hxy) (isLeast_Icc hyz)
  · intro b hb hsb hb'
    rcases Icc_subset_Icc_union_Icc (b := y) hb with h | h
    · rw [ha₁ h, hl₁ h]
      exact h₁.point b h hsb hb'
    · rw [ha₂ h, hl₂ h]
      exact h₂.point b h hsb hb'

/-- The closed chart gives both one-sided limits and a strict comparison
between the limiting exponents. -/
private lemma finish {s l : ℝ} {A L : ℝ → ℝ} (hc : diagonalCritical s l)
    (harc : Arc s s (1/2) A L) (ha : A s = s) (hl : L s = l) (ht : A (1/2) = 0) :
    boundaryCurve s l A L (L (1/2)) ∧ CurveSeparation s A L := by
  have hs : s < 1/2 := by linarith only [hc.1.2]
  have hb := right_mem_Icc.mpr hs.le
  have hp (b) (h : b ∈ Ioo s (1/2)) :=
    harc.point b (Ioo_subset_Icc_self h) h.1 h.2
  refine ⟨⟨by linarith only [hc.1.1], hs, by linarith only [hc.2.1.1], ?_,
    harc.continuousA.mono Ico_subset_Icc_self, harc.continuousL.mono Ico_subset_Icc_self,
    harc.increasing.mono Ico_subset_Icc_self, ha, hl, ?_, ?_,
    fun b h => ⟨(hp b h).candidate, (hp b h).root⟩⟩,
    fun b h => ⟨(hp b h).support, (hp b h).exterior⟩⟩
  · rw [← hl]
    exact harc.increasing (left_mem_Icc.mpr hs.le) hb hs
  · rw [← ht]
    exact (harc.continuousA _ hb).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hs)
  · exact (harc.continuousL _ hb).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hs)

end A10

open A10 in
theorem a10 : a10Spec := by
  intro hs he hm hsoft hd h04 h05 h06 h07 s l hc
  obtain ⟨A₁, L₁, h₁, ha, hl⟩ := h04 s l hc
  obtain ⟨A₂, L₂, h₂⟩ := h05 s l hc
  obtain ⟨A₃, L₃, h₃⟩ := h06 s l hc
  obtain ⟨A₄, L₄, h₄, ht, _⟩ := h07 s l hc
  have hs₁ : s < 18/100 := by linarith only [hc.1.2]
  have prep {x y A L} (h : CertifiedArc s x y A L) := prepare_arc hs he hm hc (hd s l hc) h
  obtain ⟨A₁₂, L₁₂, h₁₂, ha₁₂, hl₁₂, _⟩ :=
    combine hsoft hs₁.le (by norm_num) hs₁ (by norm_num)
      (prep h₁) (prep h₂)
  obtain ⟨A₁₂₃, L₁₂₃, h₁₂₃, ha₁₂₃, hl₁₂₃, _⟩ :=
    combine hsoft (by linarith) (by norm_num) (by linarith) (by norm_num)
      h₁₂ (prep h₃)
  obtain ⟨A, L, h, ha', hl', ht'⟩ :=
    combine hsoft (by linarith) (by norm_num) (by linarith) (by norm_num)
      h₁₂₃ (prep h₄)
  exact ⟨A, L, L (1/2), finish hc h (ha'.trans (ha₁₂₃.trans (ha₁₂.trans ha)))
    (hl'.trans (hl₁₂₃.trans (hl₁₂.trans hl))) (ht'.trans ht)⟩

end

end FivePointMonotone.Solutions.PhaseDiagram.Domain
