import FivePointMonotone.TaskStatements.PhaseDiagram.Phases
import FivePointMonotone.Solutions.Foundation.F1

namespace FivePointMonotone.Solutions.PhaseDiagram.N

open Set FivePointMonotone.Foundation FivePointMonotone.Solutions.Foundation
open FivePointMonotone.PhaseDiagram.Phases

noncomputable section

namespace N13

variable {n : ℕ} {s : Scales n} {c : Weights n} {p : Index n → DepthPair}

/-! The labels of a coexistence witness agree with the fixed disjoint regions. -/

private lemma located_bounds {r z : ℝ} (hr : 4000 ≤ r) (hlog : Real.log r + 4 < r / 8)
    (hz : |z - r + Real.log r| ≤ 4) :
    7 * r / 8 < z ∧ z < 9 * r / 8 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  have h := Real.log_nonneg (show 1 ≤ r by linarith)
  constructor <;> linarith

private lemma witness_mem (hscale : ScaleEstimates s c) (hw : GaussianWitness s c p)
    (i : Index n) : p i ∈ region s i := by
  obtain ⟨ha, hab, hb, _, _, hloc⟩ := hw.2.2.2 i
  have hR : 0 < base s := Real.exp_pos _
  have hRr : s.r + 1 ≤ base s := Real.add_one_le_exp _
  have hr := s.rLarge
  have hL : 0 < baseLow s i := pow_pos hR _
  have hprod := mul_pos hL (ha.trans hab)
  have hscaled := located_bounds hr hscale.2.1 hloc
  change 7 * s.r / 8 < s.alpha i * baseLow s i * (p i).2 ∧
    s.alpha i * baseLow s i * (p i).2 < 9 * s.r / 8 at hscaled
  refine ⟨⟨ha.le, hab.le, hb.le⟩, ?_, ?_⟩
  · have h1 : 1 ≤ (p i).2 * baseLow s i := by
      linarith only [hr, hscaled.1,
        mul_le_mul_of_nonneg_right (s.alpha_mem i).2 hprod.le]
    rw [div_le_iff₀ (pow_pos hR _), pow_succ, ← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le h1 (by linarith)
  · have h2 : (p i).2 * baseLow s i ≤ base s ^ 2 := by
      nlinarith only [hr, hRr, hscaled.2,
        mul_le_mul_of_nonneg_right (s.alpha_mem i).1 hprod.le, sq_nonneg (base s - 2)]
    rw [le_div_iff₀ (pow_pos hR _), pow_sub₀ _ hR.ne' (by omega), ← mul_assoc,
      ← div_eq_mul_inv, div_le_iff₀ (pow_pos hR _), one_mul]
    exact h2

/-- Every labelled point attains the global minimum on the two-depth triangle. -/
private def lowest (s : Scales n) (c : Weights n) (p : Index n → DepthPair) : Prop :=
  ∀ i, ∀ q ∈ depthSet, energyAt s c (p i) ≤ energyAt s c q

private lemma witness_lowest (hw : GaussianWitness s c p) : lowest s c p := by
  intro i q hq
  obtain ⟨a, ab, b, _⟩ := hw.2.2.2 i
  obtain ⟨ha, hab, hb⟩ := hq
  have hx : |q.1| < 1 := by rw [abs_of_nonneg ha]; linarith
  have hy : |q.2| < 1 := by rw [abs_of_nonneg (ha.trans hab)]; linarith
  have hu : |(p i).1| ≤ 1 := by rw [abs_of_pos a]; linarith
  have hv : |(p i).2| ≤ 1 := by rw [abs_of_pos (a.trans ab)]; linarith
  have h := (hw.2.2.1.1 i).2 _ (f1.depthValid _ _ hx hy)
  have he : pullbackPotential (gaussian s c) = mixture s c := by
    funext t
    unfold pullbackPotential gaussian
    rw [show 1 - (2 - 2 * t) / 2 = t by ring]
  rw [he, f1.depthEnergy_eq _ _ _ hu hv, f1.depthEnergy_eq _ _ _ hx.le hy.le] at h
  exact h

/-- The output lives in a fixed compact set, since the regions only depend on `r`. -/
private def candidates (s : Scales n) : Set (Weights n × (Index n → DepthPair)) :=
  weightBox n ×ˢ {p | ∀ i, p i ∈ region s i}

private lemma compact_candidates (hreg : RegionEstimate s c) : IsCompact (candidates s) := by
  have hbox : IsCompact (weightBox n) :=
    isCompact_pi_infinite (s := fun _ : Fin n => Icc (9 / 10 : ℝ) (11 / 10))
      (fun _ => isCompact_Icc)
  exact hbox.prod (isCompact_pi_infinite (s := region s) (fun i => (hreg.1 i).1))

/-- Regional uniqueness identifies the point tuple. Equal energies then identify its
weight vector with the unique balanced vector of N11. -/
private lemma unique_lowest (h09 : n09Spec) (h08 : n08Spec) (h07 : n07Spec)
    (h06 : n06Spec) (h10 : n10Spec) (h11 : n11Spec) (s : Scales n)
    (u v : candidates s) (hu : lowest s u.1.1 u.1.2) (hv : lowest s v.1.1 v.1.2) :
    u = v := by
  have hscale := h06 n s
  have hreg (d) (hd : d ∈ weightBox n) := h07 n s d hd (hscale d hd)
  have hmin (d) (hd : d ∈ weightBox n) :=
    h09 n s d hd (hscale d hd) (hreg d hd)
      (h08 n s d hd (hscale d hd) (hreg d hd))
  choose! P hP using hmin
  obtain ⟨c₀, _, _, huniq, _⟩ := h11 n s P hscale hreg hP (h10 n s P hscale hP)
  have identify (y : candidates s) (hy : lowest s y.1.1 y.1.2) :
      y.val = (c₀, P c₀) := by
    have hc : y.1.1 ∈ weightBox n := y.property.1
    have hmem (i) : y.1.2 i ∈ region s i := y.property.2 i
    have hp : y.1.2 = P y.1.1 := by
      funext i
      exact ((hP _ hc).1 i).2.1 _ ⟨hmem i, fun q hq => hy i q hq.1⟩
    have heq (i j : Index n) : minimumValue s P y.1.1 i ≤ minimumValue s P y.1.1 j := by
      unfold minimumValue
      rw [← hp]
      exact hy i _ (hmem j).1
    have hd := huniq _ ⟨hc, fun j => sub_eq_zero.mpr (le_antisymm
      (heq j.castSucc j.succ) (heq j.succ j.castSucc))⟩
    exact Prod.ext hd (hp.trans (congrArg P hd))
  exact Subtype.ext ((identify u hu).trans (identify v hv).symm)

/-! Joint continuity in all scale factors. We order the coordinates as β then α,
so that the first block controls the shallow depths. -/

private abbrev Parameters (n : ℕ) := Fin ((n + 1) + (n + 1)) → ℝ

private def clip (t : ℝ) : Icc (1 / 2 : ℝ) 2 := projIcc _ _ (by norm_num) t

private lemma clip_eq {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 2) : (clip t).val = t := by
  rw [clip, projIcc_of_mem _ ht]

/-- Clipping only extends the parameterization outside the box for a total map. -/
private def retune (s : Scales n) (x : Parameters n) : Scales n where
  r := s.r
  alpha i := clip (x (Fin.natAdd (n + 1) i))
  beta i := clip (x (Fin.castAdd (n + 1) i))
  rLarge := s.rLarge
  rCount := s.rCount
  alpha_mem _ := (clip _).property
  beta_mem _ := (clip _).property

variable {X : Type*} [TopologicalSpace X] {x : X → Parameters n} {d : X → Weights n}

private lemma continuous_mixture (s : Scales n) (hx : Continuous x) (hd : Continuous d)
    {t : X → ℝ} (ht : Continuous t) :
    Continuous fun z => mixture (retune s (x z)) (d z) (t z) := by
  have hclip : Continuous clip := continuous_projIcc (h := by norm_num)
  have hcoord (i) : Continuous fun z => (clip (x z i)).val :=
    (hclip.comp ((continuous_apply i).comp hx)).subtype_val
  have hl (i) : Continuous fun z => low (retune s (x z)) i :=
    (hcoord (Fin.natAdd (n + 1) i)).mul (continuous_const (y := baseLow s i))
  have hh (i) : Continuous fun z => high (retune s (x z)) i :=
    (hcoord (Fin.castAdd (n + 1) i)).mul (continuous_const (y := baseHigh s i))
  have hcoef (i : Index n) : Continuous fun z => coefficient (d z) i := by
    by_cases hi : 0 < i.val
    · simp only [coefficient, hi, ↓reduceDIte]
      exact (continuous_apply _).comp hd
    · simp only [coefficient, hi, ↓reduceDIte]
      exact continuous_const
  exact (((continuous_const (y := bigExponent s)).mul ht).rexp.add
    (continuous_finsetSum _ fun i _ => ((hl i).mul ht).rexp)).add
      (continuous_finsetSum _ fun i _ => (hcoef i).mul ((hh i).mul ht).rexp)

private lemma continuous_energy (s : Scales n) (hx : Continuous x) (hd : Continuous d)
    {q : X → DepthPair} (hq : Continuous q) :
    Continuous fun z => energyAt (retune s (x z)) (d z) (q z) := by
  have h (t : X → ℝ) (ht : Continuous t) := continuous_mixture s hx hd ht
  unfold energyAt familyEnergy depthEnergy
  exact ((((continuous_const.mul (h _ hq.fst.neg)).add
    (continuous_const.mul (h _ hq.snd.neg))).add
      (continuous_const.mul (h _ (hq.fst.mul hq.snd)))).add
        (h _ ((continuous_const.mul (hq.fst.pow 2)).sub continuous_const))).add
          (h _ ((continuous_const.mul (hq.snd.pow 2)).sub continuous_const))

/-- The joint graph of the weight and the entire tuple of depths is closed. This
avoids taking limits of the balancing iteration as the scales vary. -/
private lemma continuous_witness (coexist : CoexistenceResult)
    (h09 : n09Spec) (h08 : n08Spec) (h07 : n07Spec) (h06 : n06Spec)
    (h10 : n10Spec) (h11 : n11Spec) (s : Scales n) :
    ∃ F : Parameters n → candidates s, Continuous F ∧
      ∀ x, GaussianWitness (retune s x) (F x).1.1 (F x).1.2 := by
  have hex (x : Parameters n) :
      ∃ y : candidates s, GaussianWitness (retune s x) y.1.1 y.1.2 := by
    obtain ⟨c, p, hw, _⟩ := coexist n (retune s x)
    have hp := witness_mem (h06 n (retune s x) c hw.1) hw
    exact ⟨⟨(c, p), hw.1, hp⟩, hw⟩
  choose F hF using hex
  refine ⟨F, ?_, hF⟩
  obtain ⟨c, _, hw, _⟩ := coexist n s
  let _ : CompactSpace (candidates s) := isCompact_iff_compactSpace.mp
    (compact_candidates (h07 n s c hw.1 (h06 n s c hw.1)))
  apply continuous_of_isClosed_graph
  have heq : Function.graph F =
      {z : Parameters n × candidates s | lowest (retune s z.1) z.2.1.1 z.2.1.2} := by
    ext ⟨x, y⟩
    change F x = y ↔ lowest (retune s x) y.1.1 y.1.2
    constructor
    · rintro rfl
      exact witness_lowest (hF x)
    · exact unique_lowest h09 h08 h07 h06 h10 h11 (retune s x) (F x) y
        (witness_lowest (hF x))
  rw [heq]
  simp only [lowest, ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun q => isClosed_iInter fun _ => ?_
  have hy : Continuous fun z : Parameters n × candidates s => z.2.val :=
    continuous_snd.subtype_val
  exact isClosed_le
    (continuous_energy s continuous_fst hy.fst ((continuous_apply i).comp hy.snd))
    (continuous_energy s continuous_fst hy.fst (continuous_const (y := q)))

/-! Simultaneous prescription of depths by the box intermediate value theorem. -/

/-- The sign of the unnormalized residual agrees with that of its rescaling by K/r. -/
private lemma face_signs {r K v w x : ℝ} (hr : 4000 ≤ r) (hlog : Real.log r + 4 < r / 8)
    (hK : 0 < K) (hv : |(clip x).val * K * v - r + Real.log r| ≤ 4)
    (hw : w ∈ Icc (3 * r / (4 * K)) (5 * r / (4 * K))) :
    (x = 1 / 2 → 0 ≤ v - w) ∧ (x = 2 → v - w ≤ 0) := by
  have h := located_bounds hr hlog hv
  have h4 : 0 < 4 * K := by positivity
  constructor
  · intro hx
    rw [hx, clip_eq (by norm_num)] at h
    apply sub_nonneg.mpr
    apply (mul_le_mul_iff_left₀ hK).mp
    linarith only [hr, h.1, (le_div_iff₀ h4).mp hw.2]
  · intro hx
    rw [hx, clip_eq (by norm_num)] at h
    apply sub_nonpos.mpr
    apply (mul_le_mul_iff_left₀ hK).mp
    linarith only [hr, h.2, (div_le_iff₀ h4).mp hw.1]

private def residual (q p : Index n → DepthPair) : Parameters n :=
  Fin.append (fun i => (q i).1 - (p i).1) (fun i => (q i).2 - (p i).2)

private lemma continuous_residual (F : Parameters n → candidates s) (hF : Continuous F)
    (p : Index n → DepthPair) : Continuous fun x => residual (F x).1.2 p := by
  have hq (i : Index n) : Continuous fun x => (F x).1.2 i :=
    (continuous_apply i).comp hF.subtype_val.snd
  apply continuous_pi
  intro j
  cases j using Fin.addCases with
  | left i =>
    simp only [residual, Fin.append_left]
    exact (hq i).fst.sub continuous_const
  | right i =>
    simp only [residual, Fin.append_right]
    exact (hq i).snd.sub continuous_const

private lemma residual_signs (h06 : n06Spec) (ht : ∀ i, Target s i (p i))
    {x : Parameters n} {q : Index n → DepthPair} (hw : GaussianWitness (retune s x) c q)
    (j : Fin ((n + 1) + (n + 1))) :
    (x j = 1 / 2 → 0 ≤ residual q p j) ∧ (x j = 2 → residual q p j ≤ 0) := by
  have hlog : Real.log s.r + 4 < s.r / 8 := (h06 n (retune s x) c hw.1).2.1
  have hR : 0 < base s := Real.exp_pos _
  cases j using Fin.addCases with
  | left i =>
    rw [residual, Fin.append_left]
    exact face_signs s.rLarge hlog (show 0 < baseHigh s i from pow_pos hR _)
      (hw.2.2.2 i).2.2.2.2.1 (ht i).1
  | right i =>
    rw [residual, Fin.append_right]
    exact face_signs s.rLarge hlog (show 0 < baseLow s i from pow_pos hR _)
      (hw.2.2.2 i).2.2.2.2.2 (ht i).2

private lemma eq_of_residual_zero {q : Index n → DepthPair} (h : residual q p = 0) :
    q = p := by
  funext i
  apply Prod.ext
  · simpa only [residual, Fin.append_left, Pi.zero_apply, sub_eq_zero] using
      congrFun h (Fin.castAdd (n + 1) i)
  · simpa only [residual, Fin.append_right, Pi.zero_apply, sub_eq_zero] using
      congrFun h (Fin.natAdd (n + 1) i)

end N13

open N13

/-- All prescribed pairs are realized by a single mixture with the original value of r. -/
theorem n13 : n13Spec := by
  intro hbox coexist h09 h08 h07 h06 h10 h11 n s p ht
  obtain ⟨F, hF, hw⟩ := continuous_witness coexist h09 h08 h07 h06 h10 h11 s
  obtain ⟨x, _, hx⟩ := hbox ((n + 1) + (n + 1)) (fun _ => 1 / 2) (fun _ => 2)
    (fun x => residual (F x).1.2 p) (fun _ => by norm_num)
    (continuous_residual F hF p).continuousOn
    (fun x _ j => (residual_signs h06 ht (hw x) j).1)
    (fun x _ j => (residual_signs h06 ht (hw x) j).2)
  refine ⟨retune s x, rfl, (F x).1.1, ?_⟩
  rw [← eq_of_residual_zero hx]
  exact hw x

end

end FivePointMonotone.Solutions.PhaseDiagram.N
