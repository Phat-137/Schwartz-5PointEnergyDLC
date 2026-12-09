import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.RadialRoot
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Sign of the diagonal kernel on the radial branch

In coordinates (s, u) with u = l*s, the normalized radial balance D
decreases in both arguments, whereas D + 2K decreases in s and increases
in u. Comparing a radial root to the given joint root gives K ≥ 0.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N13
open FivePointMonotone.PhaseDiagram.Domain Set Fixed
noncomputable section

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
private lemma partial_signs {s u : ℝ} (hs : s ∈ Icc (150/1000) (158/1000))
    (hu : u ∈ Icc (930/1000) 1) :
    Du s u < 0 ∧ Ds s u < 0 ∧ 0 < Du s u + 2*Ku s u ∧ Ds s u + 2*Ks s u < 0 := by
  have ha := Holds.input (150*10^23) (158*10^23) hs (by norm_num [S]) (by norm_num [S])
  have hb := Holds.input (930*10^23) (10^26) hu (by norm_num [S]) (by norm_num [S])
  have hku := hold_Ku ha hb
  have hks := hold_Ks ha hb
  exact ⟨(hold_Du ha hb).negative (by decide +kernel), (hold_Ds ha hb).negative (by decide +kernel),
    ((hold_Du ha hb).add (Holds.two.mul hku)).positive (by decide +kernel),
    ((hold_Ds ha hb).add (Holds.two.mul hks)).negative (by decide +kernel)⟩

private def J (s u : ℝ) := hatD s u + 2*hatK s u

private lemma der_Ju (s u : ℝ) :
    HasDerivAt (J s) (Du s u + 2*Ku s u) u :=
  (der_D s u).fun_add ((der_K s u).const_mul 2)

private lemma der_Js {s : ℝ} (hs : 0 < s) (u : ℝ) :
    HasDerivAt (fun t => J t u) (Ds s u + 2*Ks s u) s :=
  (der_Ds hs u).fun_add ((der_Ks hs u).const_mul 2)

private lemma normalized_k {s : ℝ} (hs : 0 < s) (x : ℝ) :
    k x s = Real.exp (x * -s) * hatK s (x*s) := by
  have he : Real.exp (x * (2*s^2 - 1)) =
      Real.exp (x * -s) * Real.exp (-hatQ s * (x*s)) := by
    rw [← Real.exp_add]
    congr 1
    unfold hatQ
    field_simp
    ring
  unfold k gaussian hatK
  rw [he]
  ring

private lemma normalized_radial {s : ℝ} (hs : 0 < s) (x : ℝ) :
    radial s x = Real.exp (x * -s) * hatD s (x*s) := by
  have he : Real.exp (x * (2*s^2 - 1)) =
      Real.exp (x * -s) * Real.exp (-hatQ s * (x*s)) := by
    rw [← Real.exp_add]
    congr 1
    unfold hatQ
    field_simp
    ring
  have hp : Real.exp (x * s^2) = Real.exp (x * -s) * Real.exp (hatP s * (x*s)) := by
    rw [← Real.exp_add]
    congr 1
    unfold hatP
    ring
  unfold radial gaussian hatD
  rw [he, hp]
  ring

private lemma spos {s : ℝ} (hs : s ∈ Icc (150/1000) (158/1000)) : 0 < s :=
  lt_of_lt_of_le (by norm_num) hs.1

private lemma compare_roots {s t u v : ℝ} (hs : s ∈ Icc (150/1000) (158/1000))
    (ht : t ∈ Icc (150/1000) (158/1000)) (hu : u ∈ Icc (930/1000) 1)
    (hv : v ∈ Icc (930/1000) 1) (hst : s ≤ t) (hd : hatD s u = 0)
    (hd' : hatD t v = 0) (hk : hatK t v = 0) : 0 ≤ hatK s u := by
  have hds : StrictAntiOn (fun x => hatD x v) (Icc (150/1000) (158/1000)) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
      (fun _ hx => (der_Ds (spos hx) v).continuousAt.continuousWithinAt)
      (fun _ hx => (der_Ds (spos (interior_subset hx)) v).hasDerivWithinAt)
      (fun _ hx => (partial_signs (interior_subset hx) hv).2.1)
  have hdu : StrictAntiOn (hatD s) (Icc (930/1000) 1) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
      (fun x _ => (der_D s x).continuousAt.continuousWithinAt)
      (fun x _ => (der_D s x).hasDerivWithinAt)
      (fun _ hx => (partial_signs hs (interior_subset hx)).1)
  have hvu : v ≤ u := by
    by_contra! hlt
    have hdv : hatD t v ≤ hatD s v := hds.antitoneOn hs ht hst
    linarith only [hdv, hd, hd', hdu hu hv hlt]
  have hju : StrictMonoOn (J s) (Icc (930/1000) 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun x _ => (der_Ju s x).continuousAt.continuousWithinAt)
      (fun x _ => (der_Ju s x).hasDerivWithinAt)
      (fun _ hx => (partial_signs hs (interior_subset hx)).2.2.1)
  have hjs : StrictAntiOn (fun x => J x v) (Icc (150/1000) (158/1000)) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
      (fun _ hx => (der_Js (spos hx) v).continuousAt.continuousWithinAt)
      (fun _ hx => (der_Js (spos (interior_subset hx)) v).hasDerivWithinAt)
      (fun _ hx => (partial_signs (interior_subset hx) hv).2.2.2)
  have h := (hjs.antitoneOn hs ht hst).trans (hju.monotoneOn hv hu hvu)
  unfold J at h
  linarith only [h, hd, hd', hk]

private lemma root_range {s l : ℝ} (hs : s ∈ Icc (15095/100000) (15778/100000))
    (hl : 0 < l) (hr : radial s l = 0) : 62/10 ≤ l := by
  have ha : Holds ⟨15095*10^21,15095*10^21,true⟩ (15095/100000) := by intro _; norm_num [S]
  have hb : Holds ⟨15778*10^21,15778*10^21,true⟩ (15778/100000) := by intro _; norm_num [S]
  have hu : Holds ⟨62*10^25,62*10^25,true⟩ (62/10) := by intro _; norm_num [S]
  have hv : Holds 7 7 := by change Holds (Box.lit 7) _; simpa using Holds.num 7
  exact (N12.radial_root_bounds (u := 62/10) (v := 7) hs (by norm_num) (by norm_num)
    le_rfl (by norm_num) le_rfl hl hr ((N12.hold_radial hb hu).positive (by decide +kernel))
    ((N12.hold_radial ha hv).negative (by decide +kernel))).1

theorem k_nonneg {s l s₀ l₀ : ℝ} {p : Param} (h₀ : stableCritical s₀ l₀)
    (hs : s ∈ Icc (15095/100000) s₀) (hp : RadialCompetitor s l p) : 0 ≤ k l s := by
  obtain ⟨ht, hv, hd', hk⟩ := h₀
  obtain ⟨-, -, -, -, hl, hd, -⟩ := hp
  have hs' : s ∈ Icc (150/1000) (158/1000) :=
    ⟨by linarith only [hs.1], by linarith only [hs.2, ht.2]⟩
  have ht' : s₀ ∈ Icc (150/1000) (158/1000) :=
    ⟨hs'.1.trans hs.2, by linarith only [ht.2]⟩
  rw [normalized_k (spos hs')]
  refine mul_nonneg (Real.exp_pos _).le ?_
  by_cases h : 1 ≤ l*s
  · unfold hatK
    have := spos hs'
    exact add_nonneg (sub_nonneg.mpr h) (by positivity)
  have hu := root_range (s := s) ⟨hs.1, by linarith only [ht.2,hs.2]⟩ hl hd
  have hu' : 930/1000 ≤ l*s :=
    le_trans (by norm_num) (mul_le_mul hu hs'.1 (by norm_num) hl.le)
  have hv' : l₀*s₀ ∈ Icc (930/1000) 1 :=
    ⟨le_trans (by norm_num) (mul_le_mul hv.1 ht.1 (by norm_num)
      (le_trans (by norm_num) hv.1)),
      le_trans (mul_le_mul hv.2 ht.2 (spos ht').le (by norm_num)) (by norm_num)⟩
  rw [normalized_radial (spos hs')] at hd
  rw [normalized_radial (spos ht')] at hd'
  rw [normalized_k (spos ht')] at hk
  exact compare_roots hs' ht' ⟨hu', le_of_not_ge h⟩ hv' hs.2
    ((mul_eq_zero.mp hd).resolve_left (Real.exp_pos _).ne')
    ((mul_eq_zero.mp hd').resolve_left (Real.exp_pos _).ne')
    ((mul_eq_zero.mp hk).resolve_left (Real.exp_pos _).ne')

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N13
