import FivePointMonotone.Solutions.PhaseDiagram.Domain.Bounds
import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# PD-N08. The stable critical point and support inequalities

We work with the normalized kernels on a compact rectangle in (s, u), where
u = λs. A closed graph with compact codomain gives a continuous root of K.
The second kernel D decreases strictly along this graph, which isolates the
joint zero.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain
open FivePointMonotone.PhaseDiagram.Domain Set Fixed
noncomputable section

namespace N08

/-! Partial derivatives of the two normalized kernels. -/

private def Ku (s u : ℝ) : ℝ :=
  1 + 4*s*(2*s - hatQ s*(1 + 2*s*u))*Real.exp (-hatQ s*u)

private def Du (s u : ℝ) : ℝ :=
  -2*s*(hatP s*Real.exp (hatP s*u) - hatQ s*Real.exp (-hatQ s*u))

private lemma der_K (s u : ℝ) : HasDerivAt (hatK s) (Ku s u) u := by
  have h := hasDerivAt_id' u
  unfold hatK Ku
  refine ((h.sub_const 1).fun_add
    ((((h.const_mul (2*s)).const_add 1).const_mul (4*s)).fun_mul
      (h.const_mul (-hatQ s)).exp)).congr_deriv ?_
  ring

private lemma der_D (s u : ℝ) : HasDerivAt (hatD s) (Du s u) u := by
  have h := hasDerivAt_id' u
  unfold hatD Du
  refine ((((h.const_mul (hatP s)).exp.fun_add (h.const_mul (-hatQ s)).exp).const_mul
    (2*s)).const_sub 1).congr_deriv ?_
  ring

private def Ks (s u : ℝ) : ℝ :=
  4*(1+4*s*u)*Real.exp (-hatQ s*u) +
    4*s*(1+2*s*u)*(1/s^2+2)*u*Real.exp (-hatQ s*u)

private def Ds (s u : ℝ) : ℝ :=
  -2*(Real.exp (hatP s*u) + Real.exp (-hatQ s*u)) -
    2*s*(u*Real.exp (hatP s*u) + (1/s^2+2)*u*Real.exp (-hatQ s*u))

private lemma der_expQ {s : ℝ} (hs : 0 < s) (u : ℝ) :
    HasDerivAt (fun t => Real.exp (-hatQ t*u)) ((1/s^2+2)*u*Real.exp (-hatQ s*u)) s := by
  have h := hasDerivAt_id' s
  have hq : HasDerivAt (fun t => -hatQ t) (1/s^2+2) s := by
    unfold hatQ
    simp only [one_div]
    refine ((((h.inv hs.ne').sub_const 1).fun_sub (h.const_mul 2)).neg).congr_deriv ?_
    ring
  refine (hq.mul_const u).exp.congr_deriv ?_
  ring

private lemma der_Ks {s : ℝ} (hs : 0 < s) (u : ℝ) :
    HasDerivAt (fun t => hatK t u) (Ks s u) s := by
  have h := hasDerivAt_id' s
  unfold hatK Ks
  refine ((((h.const_mul 4).fun_mul (((h.const_mul 2).mul_const u).const_add 1)).fun_mul
    (der_expQ hs u)).const_add (u-1)).congr_deriv ?_
  ring

private lemma der_Ds {s : ℝ} (hs : 0 < s) (u : ℝ) :
    HasDerivAt (fun t => hatD t u) (Ds s u) s := by
  have h := hasDerivAt_id' s
  have hp : HasDerivAt (fun t => Real.exp (hatP t*u)) (u*Real.exp (hatP s*u)) s := by
    unfold hatP
    refine ((h.const_add 1).mul_const u).exp.congr_deriv ?_
    ring
  unfold hatD Ds
  refine (((h.const_mul 2).fun_mul (hp.fun_add (der_expQ hs u))).const_sub 1).congr_deriv ?_
  ring

/-! Fixed-precision bounds for the kernels and their partial derivatives. -/

private def pBox (a : Box) : Box := 1+a
private def qBox (a : Box) : Box := 1/a-1-2*a

private def kuBox (a b : Box) : Box :=
  1 + 4*a*(2*a - qBox a*(1+2*a*b))*(-qBox a*b).exp

private def duBox (a b : Box) : Box :=
  -2*a*(pBox a*(pBox a*b).exp - qBox a*(-qBox a*b).exp)

private def kBox (a b : Box) : Box :=
  b - 1 + 4*a*(1+2*a*b)*(-qBox a*b).exp

private def dBox (a b : Box) : Box :=
  1 - 2*a*((pBox a*b).exp + (-qBox a*b).exp)

private def ksBox (a b : Box) : Box :=
  4*(1+4*a*b)*(-qBox a*b).exp + 4*a*(1+2*a*b)*(1/a.pow 2+2)*b*(-qBox a*b).exp

private def dsBox (a b : Box) : Box :=
  -2*((pBox a*b).exp + (-qBox a*b).exp) -
    2*a*(b*(pBox a*b).exp + (1/a.pow 2+2)*b*(-qBox a*b).exp)

private lemma four : Holds 4 4 := by
  change Holds (Box.lit 4) _
  simpa using Holds.num 4

section
variable {s u : ℝ} {a b : Box}

private lemma hold_P (hs : Holds a s) : Holds (pBox a) (hatP s) :=
  Holds.one.add hs

private lemma hold_Q (hs : Holds a s) : Holds (qBox a) (hatQ s) :=
  ((Holds.one.div hs).sub Holds.one).sub (Holds.two.mul hs)

private lemma hold_Ku (hs : Holds a s) (hu : Holds b u) : Holds (kuBox a b) (Ku s u) :=
  Holds.one.add (((four.mul hs).mul ((Holds.two.mul hs).sub
    ((hold_Q hs).mul (Holds.one.add ((Holds.two.mul hs).mul hu))))).mul
      ((hold_Q hs).neg.mul hu).exp)

private lemma hold_Du (hs : Holds a s) (hu : Holds b u) : Holds (duBox a b) (Du s u) :=
  (Holds.two.neg.mul hs).mul (((hold_P hs).mul ((hold_P hs).mul hu).exp).sub
    ((hold_Q hs).mul ((hold_Q hs).neg.mul hu).exp))

private lemma hold_K (hs : Holds a s) (hu : Holds b u) : Holds (kBox a b) (hatK s u) :=
  (hu.sub Holds.one).add (((four.mul hs).mul
    (Holds.one.add ((Holds.two.mul hs).mul hu))).mul ((hold_Q hs).neg.mul hu).exp)

private lemma hold_D (hs : Holds a s) (hu : Holds b u) : Holds (dBox a b) (hatD s u) :=
  Holds.one.sub ((Holds.two.mul hs).mul
    (((hold_P hs).mul hu).exp.add ((hold_Q hs).neg.mul hu).exp))

private lemma hold_Ks (hs : Holds a s) (hu : Holds b u) : Holds (ksBox a b) (Ks s u) := by
  have he := ((hold_Q hs).neg.mul hu).exp
  exact ((four.mul (Holds.one.add ((four.mul hs).mul hu))).mul he).add
    (((((four.mul hs).mul (Holds.one.add ((Holds.two.mul hs).mul hu))).mul
      ((Holds.one.div (hs.pow 2)).add Holds.two)).mul hu).mul he)

private lemma hold_Ds (hs : Holds a s) (hu : Holds b u) : Holds (dsBox a b) (Ds s u) := by
  have he := ((hold_Q hs).neg.mul hu).exp
  have hp := ((hold_P hs).mul hu).exp
  exact (Holds.two.neg.mul (hp.add he)).sub ((Holds.two.mul hs).mul
    ((hu.mul hp).add ((((Holds.one.div (hs.pow 2)).add Holds.two).mul hu).mul he)))

end

/-! We certify the same four signs throughout the wide rectangle.
On the zero set of K one may add 2K to D without changing its value.
The function D + 2K increases in u and decreases in s. -/

private lemma depth_tests :
    hatK (158/1000) (993/1000) < 0 ∧ hatK (155/1000) (99/100) < 0 ∧
    2*(155/1000 : ℝ)*(Real.exp (hatP (155/1000)) +
      Real.exp (-(hatQ (155/1000))*(99/100))) < 1 := by
  have ha : Holds ⟨158*10^23,158*10^23,true⟩ (158/1000) := by intro _; norm_num [S]
  have hb : Holds ⟨993*10^23,993*10^23,true⟩ (993/1000) := by intro _; norm_num [S]
  have hc : Holds ⟨155*10^23,155*10^23,true⟩ (155/1000) := by intro _; norm_num [S]
  have hd : Holds ⟨99*10^24,99*10^24,true⟩ (99/100) := by intro _; norm_num [S]
  exact ⟨(hold_K ha hb).negative (by decide +kernel),
    (hold_K hc hd).negative (by decide +kernel),
    ((Holds.two.mul hc).mul ((hold_P hc).exp.add
      ((hold_Q hc).neg.mul hd).exp)).lt Holds.one (by decide +kernel)⟩

private lemma partial_signs {s u : ℝ} (hs : s ∈ Icc (155/1000) (158/1000))
    (hu : u ∈ Icc (993/1000) 1) :
    0 < Ku s u ∧ 0 < Ks s u ∧ 0 < Du s u + 2*Ku s u ∧ Ds s u + 2*Ks s u < 0 := by
  have ha := Holds.input (155*10^23) (158*10^23) hs (by norm_num [S]) (by norm_num [S])
  have hb := Holds.input (993*10^23) (10^26) hu (by norm_num [S]) (by norm_num [S])
  have hku := hold_Ku ha hb
  have hks := hold_Ks ha hb
  exact ⟨hku.positive (by decide +kernel), hks.positive (by decide +kernel),
    ((hold_Du ha hb).add (Holds.two.mul hku)).positive (by decide +kernel),
    ((hold_Ds ha hb).add (Holds.two.mul hks)).negative (by decide +kernel)⟩

private lemma curve_slope (s : ℝ) (hs : s ∈ Icc (155/1000) (158/1000))
    (u : ℝ) (hu : u ∈ Icc (993/1000) 1) :
    0 < deriv (hatK s) u ∧
    deriv (fun t => hatD t u) s -
      deriv (hatD s) u * deriv (fun t => hatK t u) s / deriv (hatK s) u < 0 := by
  have hpos : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
  rw [(der_K s u).deriv, (der_D s u).deriv, (der_Ks hpos u).deriv, (der_Ds hpos u).deriv]
  obtain ⟨hku, hks, hu', hs'⟩ := partial_signs hs hu
  refine ⟨hku, sub_neg.mpr ((lt_div_iff₀ hku).mpr ?_)⟩
  linarith only [mul_neg_of_neg_of_pos hs' hku, mul_pos hu' hks]

/-! A single narrow bracket works at every depth of the critical interval.
At its two vertical edges D has opposite strict signs for *all* u in the
bracket. The full range of u/s lies inside the requested exponent bounds. -/

private def s₀ : ℝ := 15777882923426 / 10^14
private def s₁ : ℝ := 15777882923428 / 10^14
private def u₀ : ℝ := 99438077150206 / 10^14
private def u₁ : ℝ := 99438077150210 / 10^14

private lemma s_le : s₀ ≤ s₁ := by norm_num [s₀, s₁]
private lemma u_le : u₀ ≤ u₁ := by norm_num [u₀, u₁]

private lemma s_sub : Icc s₀ s₁ ⊆ Icc (155/1000) (158/1000) :=
  Icc_subset_Icc (by norm_num [s₀]) (by norm_num [s₁])

private lemma u_sub : Icc u₀ u₁ ⊆ Icc (993/1000) 1 :=
  Icc_subset_Icc (by norm_num [u₀]) (by norm_num [u₁])

private lemma s_pos {s : ℝ} (hs : s ∈ Icc s₀ s₁) : 0 < s :=
  lt_of_lt_of_le (by norm_num [s₀]) hs.1

private lemma bracket_K {s : ℝ} (hs : s ∈ Icc s₀ s₁) :
    hatK s u₀ < 0 ∧ 0 < hatK s u₁ := by
  have ha := Holds.input (15777882923426*10^12) (15777882923428*10^12) hs
    (by norm_num [s₀, S]) (by norm_num [s₁, S])
  have hb : Holds ⟨99438077150206*10^12,99438077150206*10^12,true⟩ u₀ := by
    intro _; norm_num [u₀, S]
  have hc : Holds ⟨99438077150210*10^12,99438077150210*10^12,true⟩ u₁ := by
    intro _; norm_num [u₁, S]
  exact ⟨(hold_K ha hb).negative (by decide +kernel), (hold_K ha hc).positive (by decide +kernel)⟩

private lemma bracket_D {u : ℝ} (hu : u ∈ Icc u₀ u₁) :
    0 < hatD s₀ u ∧ hatD s₁ u < 0 := by
  have hb := Holds.input (99438077150206*10^12) (99438077150210*10^12) hu
    (by norm_num [u₀, S]) (by norm_num [u₁, S])
  have ha : Holds ⟨15777882923426*10^12,15777882923426*10^12,true⟩ s₀ := by
    intro _; norm_num [s₀, S]
  have hc : Holds ⟨15777882923428*10^12,15777882923428*10^12,true⟩ s₁ := by
    intro _; norm_num [s₁, S]
  exact ⟨(hold_D ha hb).positive (by decide +kernel), (hold_D hc hb).negative (by decide +kernel)⟩

private lemma bracket_l {s u : ℝ} (hs : s ∈ Icc s₀ s₁) (hu : u ∈ Icc u₀ u₁) :
    u/s ∈ Icc (6302371340488/10^12) (6302371340492/10^12) := by
  rw [mem_Icc, le_div_iff₀ (s_pos hs), div_le_iff₀ (s_pos hs)]
  unfold s₀ s₁ at hs
  unfold u₀ u₁ at hu
  constructor <;> linarith only [hs.1, hs.2, hu.1, hu.2]

/-! Existence on the thin rectangle and uniqueness on the wide u interval. -/

private lemma K_increasing {s : ℝ} (hs : s ∈ Icc s₀ s₁) :
    StrictMonoOn (hatK s) (Icc (993/1000) 1) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun u _ => (der_K s u).continuousAt.continuousWithinAt)
    (fun u _ => (der_K s u).hasDerivWithinAt)
    (fun _ hu => (partial_signs (s_sub hs) (interior_subset hu)).1)

/-- In the vertical direction there is a unique zero. Its graph is closed in
the product of the two compact intervals, so the selected root is continuous. -/
private lemma root_curve :
    ∃ U : Icc s₀ s₁ → Icc u₀ u₁, Continuous U ∧ ∀ s : Icc s₀ s₁, hatK s (U s) = 0 := by
  have hex : ∀ s : Icc s₀ s₁, ∃ u : Icc u₀ u₁, hatK s u = 0 := by
    intro s
    have hb := bracket_K s.property
    obtain ⟨u, hu, hz⟩ := intermediate_value_Icc u_le
      (show ContinuousOn (hatK s) _ from fun u _ =>
        (der_K s u).continuousAt.continuousWithinAt) ⟨hb.1.le, hb.2.le⟩
    exact ⟨⟨u, hu⟩, hz⟩
  choose U hU using hex
  refine ⟨U, continuous_of_isClosed_graph ?_, hU⟩
  have hgraph : Function.graph U =
      {p : Icc s₀ s₁ × Icc u₀ u₁ | hatK p.1 p.2 = 0} := by
    ext ⟨s, u⟩
    rw [Function.mem_graph]
    change U s = u ↔ hatK s u = 0
    refine ⟨fun he => he ▸ hU s, fun hz => Subtype.ext ?_⟩
    exact (K_increasing s.property).injOn (u_sub (U s).property) (u_sub u.property)
      ((hU s).trans hz.symm)
  rw [hgraph]
  refine isClosed_eq ?_ continuous_const
  unfold hatK hatQ
  fun_prop (disch := intro x; exact (s_pos x.1.property).ne')

private lemma joint_root :
    ∃ s ∈ Icc s₀ s₁, ∃ u ∈ Icc u₀ u₁, hatK s u = 0 ∧ hatD s u = 0 := by
  obtain ⟨U, hc, hz⟩ := root_curve
  have hd : Continuous (fun s : Icc s₀ s₁ => hatD s (U s)) := by
    unfold hatD hatP hatQ
    fun_prop (disch := intro x; exact (s_pos x.property).ne')
  let a : Icc s₀ s₁ := ⟨s₀, left_mem_Icc.mpr s_le⟩
  let b : Icc s₀ s₁ := ⟨s₁, right_mem_Icc.mpr s_le⟩
  let _ : PreconnectedSpace (Icc s₀ s₁) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨s, hs⟩ := intermediate_value_univ b a hd
    ⟨(bracket_D (U b).property).2.le, (bracket_D (U a).property).1.le⟩
  exact ⟨s, s.property, U s, (U s).property, hz s, hs⟩

private def J (s u : ℝ) := hatD s u + 2*hatK s u

private lemma der_Ju (s u : ℝ) :
    HasDerivAt (J s) (Du s u + 2*Ku s u) u :=
  (der_D s u).fun_add ((der_K s u).const_mul 2)

private lemma der_Js {s : ℝ} (hs : 0 < s) (u : ℝ) :
    HasDerivAt (fun t => J t u) (Ds s u + 2*Ks s u) s :=
  (der_Ds hs u).fun_add ((der_Ks hs u).const_mul 2)

/-- The level curve of K falls with increasing s. On it D coincides with J,
which decreases with s and increases with u, so D decreases strictly too. -/
private lemma root_decrease {s t u v : ℝ} (hs : s ∈ Icc s₀ s₁) (ht : t ∈ Icc s₀ s₁)
    (hu : u ∈ Icc (993/1000) 1) (hv : v ∈ Icc (993/1000) 1) (hst : s < t)
    (hk : hatK s u = 0) (hk' : hatK t v = 0) : hatD t v < hatD s u := by
  have hkinc : StrictMonoOn (fun x => hatK x v) (Icc s₀ s₁) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun _ hx => (der_Ks (s_pos hx) v).continuousAt.continuousWithinAt)
      (fun _ hx => (der_Ks (s_pos (interior_subset hx)) v).hasDerivWithinAt)
      (fun _ hx => (partial_signs (s_sub (interior_subset hx)) hv).2.1)
  have hvu : v < u := ((K_increasing hs).lt_iff_lt hv hu).mp
    ((hkinc hs ht hst).trans_eq (hk'.trans hk.symm))
  have hju : StrictMonoOn (J s) (Icc (993/1000) 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun x _ => (der_Ju s x).continuousAt.continuousWithinAt)
      (fun x _ => (der_Ju s x).hasDerivWithinAt)
      (fun _ hx => (partial_signs (s_sub hs) (interior_subset hx)).2.2.1)
  have hjs : StrictAntiOn (fun x => J x v) (Icc s₀ s₁) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
      (fun _ hx => (der_Js (s_pos hx) v).continuousAt.continuousWithinAt)
      (fun _ hx => (der_Js (s_pos (interior_subset hx)) v).hasDerivWithinAt)
      (fun _ hx => (partial_signs (s_sub (interior_subset hx)) hv).2.2.2)
  simpa only [J, hk, hk', mul_zero, add_zero] using
    (hjs hs ht hst).trans (hju hv hu hvu)

/-! Return to the original exponent, removing the same positive exponential
factor from both equations. -/

private lemma normalized_zeros {s : ℝ} (hs : 0 < s) (l : ℝ) :
    (radial s l = 0 ∧ k l s = 0) ↔ (hatK s (l*s) = 0 ∧ hatD s (l*s) = 0) := by
  have he : Real.exp (l * (2*s^2-1)) = Real.exp (l * -s) * Real.exp (-hatQ s * (l*s)) := by
    rw [← Real.exp_add]
    congr 1
    unfold hatQ
    field_simp
    ring
  have hp : Real.exp (l * s^2) = Real.exp (l * -s) * Real.exp (hatP s * (l*s)) := by
    rw [← Real.exp_add]
    congr 1
    unfold hatP
    ring
  have hk : k l s = Real.exp (l * -s) * hatK s (l*s) := by
    unfold k gaussian hatK
    rw [he]
    ring
  have hd : radial s l = Real.exp (l * -s) * hatD s (l*s) := by
    unfold radial gaussian hatD
    rw [he, hp]
    ring
  simp only [hk, hd, mul_eq_zero, (Real.exp_pos _).ne', false_or, and_comm]

private lemma wide_u {s l : ℝ} (hs : s ∈ Icc s₀ s₁)
    (hl : l ∈ Icc (6302371340488/10^12) (6302371340492/10^12)) :
    l*s ∈ Icc (993/1000) 1 := by
  have hl' : 0 < l := lt_of_lt_of_le (by norm_num) hl.1
  exact ⟨le_trans (by norm_num [s₀])
      (mul_le_mul hl.1 hs.1 (by norm_num [s₀]) hl'.le),
    le_trans (mul_le_mul hl.2 hs.2 (s_pos hs).le (by norm_num)) (by norm_num [s₁])⟩

private lemma critical : ∃! q : Param, stableCritical q.1 q.2 := by
  obtain ⟨s, hs, u, hu, hk, hd⟩ := joint_root
  have hz : radial s (u/s) = 0 ∧ k (u/s) s = 0 := by
    rw [normalized_zeros (s_pos hs), div_mul_cancel₀ u (s_pos hs).ne']
    exact ⟨hk, hd⟩
  refine ⟨(s,u/s), ⟨hs, bracket_l hs hu, hz⟩, ?_⟩
  rintro ⟨t, l⟩ ⟨ht, hl, hz'⟩
  obtain ⟨hk', hd'⟩ := (normalized_zeros (s_pos ht) l).mp hz'
  have hv := wide_u ht hl
  have he : t = s := by
    rcases lt_trichotomy t s with h|h|h
    · exact False.elim ((root_decrease ht hs hv (u_sub hu) h hk' hk).ne (hd.trans hd'.symm))
    · exact h
    · exact False.elim ((root_decrease hs ht (u_sub hu) hv h hk hk').ne (hd'.trans hd.symm))
  subst t
  have hu' : l*s = u :=
    (K_increasing hs).injOn hv (u_sub hu) (hk'.trans hk.symm)
  exact Prod.ext rfl ((eq_div_iff (s_pos hs).ne').mpr hu')

/-! The calibration of the supporting kernel uses the full critical box.
For the convexity check one closed depth interval suffices. -/

private def ABox (a g : Box) : Box := (qBox a).pow 2 * (2-g) - 8*a*qBox a
private def BBox (a : Box) : Box := 4*a*(qBox a).pow 2

private lemma bound_A {s γ : ℝ} {a g : Box} (hs : Holds a s) (hγ : Holds g γ) :
    Holds (ABox a g) (stabilityA s γ) := by
  have h8 : Holds 8 8 := by change Holds (Box.lit 8) _; simpa using Holds.num 8
  exact (((hold_Q hs).pow 2).mul (Holds.two.sub hγ)).sub ((h8.mul hs).mul (hold_Q hs))

private lemma bound_B {s : ℝ} {a : Box} (hs : Holds a s) : Holds (BBox a) (stabilityB s) :=
  (four.mul hs).mul ((hold_Q hs).pow 2)

private lemma stable_tail_deriv (u : ℝ) :
    deriv StableTailTest u = -Du (262/1000) u := by
  have he : StableTailTest = fun v => 1 - hatD (262/1000) v := by
    ext v
    unfold StableTailTest hatD
    ring
  rw [he, ((der_D _ _).const_sub 1).deriv]

private lemma support :
  (∀ s l, stableCritical s l →
    let u := l*s
    let gamma := stabilityGamma s u
    let A := stabilityA s gamma
    let B := stabilityB s
    let v := hatP s + hatQ s
    gamma ∈ Ioo (850/1000) (851/1000) ∧ 0 < A ∧ B-v*A < 0 ∧
    A+B*u-gamma*(hatP s)^2*Real.exp (v*u) < 0) ∧
  (∀ s ∈ Icc (1577/10000) (185/1000), ∀ gamma ∈ Icc (850/1000) (851/1000),
    let A := stabilityA s gamma
    let B := stabilityB s
    let v := hatP s + hatQ s
    0 < A ∧ gamma*(hatP s)^2 < A ∧
    gamma*(hatP s)^2 < (A+(2/5)*B)*Real.exp (-(2/5)*v)) ∧
  (23/10 + (186/10 : ℝ)*(2/5) + (86/10)*(2/5)^2) * Real.exp (-(507/100)*(2/5)) < 17/10 ∧
  deriv StableTailTest (167/1000) < 0 ∧ 0 < deriv StableTailTest (169/1000) ∧
  ∀ u ∈ Icc (167/1000) (169/1000), 1 < StableTailTest u := by
  have h25 : Holds ⟨4*10^25,4*10^25,true⟩ (2/5) := by intro _; norm_num [S]
  have h262 : Holds ⟨262*10^23,262*10^23,true⟩ (262/1000) := by intro _; norm_num [S]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s l hc
    have hs := Holds.input (15777882923426*10^12) (15777882923428*10^12) hc.1
      (by norm_num [S]) (by norm_num [S])
    have hl := Holds.input (6302371340488*10^14) (6302371340492*10^14) hc.2.1
      (by norm_num [S]) (by norm_num [S])
    have hu := hl.mul hs
    have hγ := (hold_Ku hs hu).neg.div (hold_Du hs hu)
    have hL : Holds ⟨850*10^23,850*10^23,true⟩ (850/1000) := by intro _; norm_num [S]
    have hU : Holds ⟨851*10^23,851*10^23,true⟩ (851/1000) := by intro _; norm_num [S]
    have hA := bound_A hs hγ
    have hB := bound_B hs
    have hv := (hold_P hs).add (hold_Q hs)
    simp only [stabilityGamma, (der_K _ _).deriv, (der_D _ _).deriv]
    exact ⟨⟨hL.lt hγ (by decide +kernel), hγ.lt hU (by decide +kernel)⟩,
      hA.positive (by decide +kernel), (hB.sub (hv.mul hA)).negative (by decide +kernel),
      ((hA.add (hB.mul hu)).sub ((hγ.mul ((hold_P hs).pow 2)).mul
        (hv.mul hu).exp)).negative (by decide +kernel)⟩
  · intro s hs' g hg'
    have hs := Holds.input (1577*10^22) (185*10^23) hs' (by norm_num [S]) (by norm_num [S])
    have hg := Holds.input (850*10^23) (851*10^23) hg' (by norm_num [S]) (by norm_num [S])
    have hA := bound_A hs hg
    have hB := bound_B hs
    have hv := (hold_P hs).add (hold_Q hs)
    have hp := hg.mul ((hold_P hs).pow 2)
    exact ⟨hA.positive (by decide +kernel), hp.lt hA (by decide +kernel),
      hp.lt ((hA.add (h25.mul hB)).mul (h25.neg.mul hv).exp) (by decide +kernel)⟩
  · have ha : Holds ⟨23*10^25,23*10^25,true⟩ (23/10) := by intro _; norm_num [S]
    have hb : Holds ⟨186*10^25,186*10^25,true⟩ (186/10) := by intro _; norm_num [S]
    have hc : Holds ⟨86*10^25,86*10^25,true⟩ (86/10) := by intro _; norm_num [S]
    have hd : Holds ⟨507*10^24,507*10^24,true⟩ (507/100) := by intro _; norm_num [S]
    have he : Holds ⟨17*10^25,17*10^25,true⟩ (17/10) := by intro _; norm_num [S]
    exact (((ha.add (hb.mul h25)).add (hc.mul (h25.pow 2))).mul
      (hd.neg.mul h25).exp).lt he (by decide +kernel)
  · have hu : Holds ⟨167*10^23,167*10^23,true⟩ (167/1000) := by intro _; norm_num [S]
    rw [stable_tail_deriv]
    exact (hold_Du h262 hu).neg.negative (by decide +kernel)
  · have hu : Holds ⟨169*10^23,169*10^23,true⟩ (169/1000) := by intro _; norm_num [S]
    rw [stable_tail_deriv]
    exact (hold_Du h262 hu).neg.positive (by decide +kernel)
  · intro u h
    have hu := Holds.input (167*10^23) (169*10^23) h (by norm_num [S]) (by norm_num [S])
    exact Holds.one.lt ((Holds.two.mul h262).mul
      (((hold_P h262).mul hu).exp.add ((hold_Q h262).neg.mul hu).exp)) (by decide +kernel)

end N08

theorem n08 : FivePointMonotone.PhaseDiagram.Domain.n08Spec :=
  ⟨N08.critical, N08.depth_tests.1, N08.depth_tests.2.1, N08.depth_tests.2.2,
    N08.curve_slope, N08.support⟩

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain
