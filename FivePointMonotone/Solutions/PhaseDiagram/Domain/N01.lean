import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# PD-N01. The square critical point

At fixed exponent the radial equation singles out the minimum of the energy gap
on the depth interval. The minimum value varies continuously by compactness and
decreases strictly by comparison at a fixed depth. This reduces the joint root
problem to two applications of the intermediate value theorem.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain
open FivePointMonotone.PhaseDiagram.Domain Set
noncomputable section

namespace N01

private def s₀ : ℝ := 15095585984 / 10^11
private def s₁ : ℝ := 15095585986 / 10^11
private def l₀ : ℝ := 688616081062 / 10^11
private def l₁ : ℝ := 688616081064 / 10^11

private lemma s_le : s₀ ≤ s₁ := by norm_num [s₀, s₁]
private lemma l_le : l₀ ≤ l₁ := by norm_num [l₀, l₁]

variable {s l : ℝ}

private lemma s_nonneg (hs : s ∈ Icc s₀ s₁) : 0 ≤ s :=
  le_trans (by norm_num [s₀] : 0 ≤ s₀) hs.1

private lemma l_pos (hl : l ∈ Icc l₀ l₁) : 0 < l :=
  lt_of_lt_of_le (by norm_num [l₀] : 0 < l₀) hl.1

/-! The explicit gap and its two partial derivatives. -/

private lemma gap_square (s l : ℝ) :
    gap l (square s) =
      4 * gaussian l (-s) + 4 * gaussian l (s^2) + 2 * gaussian l (2*s^2-1) -
        6 - 3 * gaussian l (-(1/2)) - gaussian l (-1) := by
  unfold gap energyAt familyEnergy FivePointMonotone.Foundation.depthEnergy square endpoint
  simp only [neg_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_sub, ← sq, show (2:ℝ)*(1/2)^2 - 1 = -(1/2) by norm_num,
    show gaussian l 0 = 1 by simp [gaussian]]
  ring

private lemma gap_depth (l s : ℝ) :
    HasDerivAt (fun x => gap l (square x)) (-4*l * radial s l) s := by
  simp_rw [gap_square]
  unfold radial gaussian
  have h₁ := ((hasDerivAt_id' s).neg.const_mul l).exp.const_mul 4
  have h₂ := ((hasDerivAt_pow 2 s).const_mul l).exp.const_mul 4
  have h₃ := ((((hasDerivAt_pow 2 s).const_mul 2).sub_const 1).const_mul l).exp.const_mul 2
  convert (((((h₁.add h₂).add h₃).sub_const 6).sub_const
    (3 * Real.exp (l * -(1/2)))).sub_const (Real.exp (l * -1))) using 1
  simp only [Pi.neg_apply]
  ring

private lemma gaussian_deriv (l x : ℝ) :
    HasDerivAt (fun y => gaussian y x) (x * gaussian l x) l := by
  unfold gaussian
  convert ((hasDerivAt_id' l).mul_const x).exp using 1
  ring

private lemma gap_deriv (s l : ℝ) :
    deriv (fun x => gap x (square s)) l =
      4 * (-s * gaussian l (-s)) + 4 * (s^2 * gaussian l (s^2)) +
        2 * ((2*s^2-1) * gaussian l (2*s^2-1)) -
        3 * (-(1/2) * gaussian l (-(1/2))) - (-1 * gaussian l (-1)) := by
  simp_rw [gap_square]
  have h₁ := (gaussian_deriv l (-s)).const_mul 4
  have h₂ := (gaussian_deriv l (s^2)).const_mul 4
  have h₃ := (gaussian_deriv l (2*s^2-1)).const_mul 2
  exact (((((h₁.add h₂).add h₃).sub_const 6).sub
    ((gaussian_deriv l (-(1/2))).const_mul 3)).sub (gaussian_deriv l (-1))).deriv

private lemma radial_deriv (s l : ℝ) :
    deriv (radial s) l =
      -s * gaussian l (-s) -
        2*s * (s^2 * gaussian l (s^2) + (2*s^2-1) * gaussian l (2*s^2-1)) :=
  ((gaussian_deriv l (-s)).sub (((gaussian_deriv l (s^2)).add
    (gaussian_deriv l (2*s^2-1))).const_mul (2*s))).deriv

private lemma moment_square {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    shiftedMoment n (square s) =
      4 * (1-s)^n + 4 * (1+s^2)^n + 2 * (2*s^2)^n - 6 - 3 * (1/2 : ℝ)^n := by
  unfold shiftedMoment momentAt familyEnergy FivePointMonotone.Foundation.depthEnergy square endpoint
  simp only [← sq, ← sub_eq_add_neg, neg_zero, zero_mul, add_zero, one_pow,
    show (1:ℝ) - 1/2 = 1/2 by norm_num,
    show (1:ℝ) + (2*(1/2)^2 - 1) = 1/2 by norm_num,
    show (1:ℝ) + (2*0^2 - 1) = 0 by norm_num,
    show 1 + (2*s^2 - 1) = 2*s^2 by ring, zero_pow (Nat.ne_of_gt hn)]
  ring

/-! Radial monotonicity and the continuous minimum value. -/

private lemma radial_anti (hl : 0 < l) :
    StrictAntiOn (fun x => radial x l) (Icc s₀ s₁) := by
  intro x hx y hy hxy
  have hx₀ := s_nonneg hx
  have hy₀ := s_nonneg hy
  have hsq := pow_le_pow_left₀ hx₀ hxy.le 2
  have hg : StrictMono (gaussian l) :=
    fun _ _ h => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hl)
  dsimp only [radial]
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine add_lt_add_of_lt_of_le (hg (neg_lt_neg hxy)) (neg_le_neg ?_)
  apply mul_le_mul (mul_le_mul_of_nonneg_left hxy.le (by norm_num))
  · exact add_le_add (hg.monotone hsq) (hg.monotone (by linarith only [hsq]))
  · unfold gaussian
    positivity
  · positivity

private lemma radial_zero {a b : ℝ} (hab : a ≤ b)
    (ha : 0 < radial a l) (hb : radial b l < 0) :
    ∃ x ∈ Icc a b, radial x l = 0 := by
  have hc : Continuous (fun x => radial x l) := by unfold radial gaussian; fun_prop
  exact intermediate_value_Icc' hab hc.continuousOn ⟨hb.le, ha.le⟩

private def minGap (l : ℝ) := sInf ((fun s => gap l (square s)) '' Icc s₀ s₁)

private lemma minGap_cont : Continuous minGap := by
  refine isCompact_Icc.continuous_sInf (f := fun l s => gap l (square s)) ?_
  change Continuous (fun p : ℝ × ℝ => gap p.1 (square p.2))
  unfold gap energyAt familyEnergy FivePointMonotone.Foundation.depthEnergy square endpoint gaussian
  fun_prop

private lemma radial_min (hl : 0 < l) (hs : s ∈ Icc s₀ s₁) (hr : radial s l = 0)
    {t : ℝ} (ht : t ∈ Icc s₀ s₁) : gap l (square s) ≤ gap l (square t) := by
  have hc : Continuous (fun x => gap l (square x)) :=
    continuous_iff_continuousAt.mpr fun x => (gap_depth l x).continuousAt
  have hm := (radial_anti hl).antitoneOn
  rcases le_total t s with h | h
  · have ha : AntitoneOn (fun x => gap l (square x)) (Icc s₀ s) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc.continuousOn
        (fun x _ => (gap_depth l x).hasDerivWithinAt) ?_
      intro x hx
      obtain ⟨hx₀, hxs⟩ := interior_subset hx
      have hpos : 0 ≤ radial x l := hr ▸ hm ⟨hx₀, hxs.trans hs.2⟩ hs hxs
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (by norm_num) hl.le) hpos
    exact ha ⟨ht.1, h⟩ ⟨hs.1, le_rfl⟩ h
  · have ha : MonotoneOn (fun x => gap l (square x)) (Icc s s₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
        (fun x _ => (gap_depth l x).hasDerivWithinAt) ?_
      intro x hx
      obtain ⟨hsx, hx₁⟩ := interior_subset hx
      have hneg : radial x l ≤ 0 := hr ▸ hm hs ⟨hs.1.trans hsx, hx₁⟩ hsx
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
        (by norm_num) hl.le) hneg
    exact ha ⟨le_rfl, hs.2⟩ ⟨h, ht.2⟩ h

private lemma minGap_eq (hl : 0 < l) (hs : s ∈ Icc s₀ s₁) (hr : radial s l = 0) :
    minGap l = gap l (square s) := by
  apply IsLeast.csInf_eq
  refine ⟨⟨s, hs, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact radial_min hl hs hr ht

/-- Compare the two minima using the minimizing depth for the smaller exponent.
The derivative at this fixed depth gives a strict decrease. -/
private lemma critical_unique
    (roots : ∀ l ∈ Icc l₀ l₁, ∃ s ∈ Icc s₀ s₁, radial s l = 0)
    (lower : 0 < minGap l₀) (upper : gap l₁ (square s₀) < 0)
    (slope : ∀ s ∈ Icc s₀ s₁, ∀ v ∈ Icc l₀ l₁, deriv (fun x => gap x (square s)) v < 0) :
    ∃! q : Param, squareCritical q.1 q.2 := by
  have dec : StrictAntiOn minGap (Icc l₀ l₁) := by
    intro x hx y hy hxy
    obtain ⟨s, hs, hr⟩ := roots x hx
    obtain ⟨t, ht, hr'⟩ := roots y hy
    have hanti : StrictAntiOn (fun v => gap v (square s)) (Icc l₀ l₁) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (by unfold gap energyAt familyEnergy FivePointMonotone.Foundation.depthEnergy gaussian
            fun_prop)
        (fun v hv => slope s hs v (interior_subset hv))
    rw [minGap_eq (l_pos hx) hs hr, minGap_eq (l_pos hy) ht hr']
    exact (radial_min (l_pos hy) ht hr' hs).trans_lt (hanti hx hy hxy)
  have upper' : minGap l₁ < 0 := by
    have hl := l_pos (right_mem_Icc.mpr l_le)
    obtain ⟨t, ht, hr⟩ := roots l₁ (right_mem_Icc.mpr l_le)
    rw [minGap_eq hl ht hr]
    exact (radial_min hl ht hr (left_mem_Icc.mpr s_le)).trans_lt upper
  obtain ⟨l, hl, he⟩ :=
    intermediate_value_Icc' l_le minGap_cont.continuousOn ⟨upper'.le, lower.le⟩
  obtain ⟨s, hs, hr⟩ := roots l hl
  have hg := (minGap_eq (l_pos hl) hs hr).symm.trans he
  refine ⟨(s,l), ⟨hs, hl, hr, hg⟩, ?_⟩
  rintro ⟨t, v⟩ ⟨ht, hv, hr', hg'⟩
  have he' : minGap v = 0 := (minGap_eq (l_pos hv) ht hr').trans hg'
  have hv' : v = l := dec.injOn hv hl (he'.trans he.symm)
  subst v
  exact Prod.ext ((radial_anti (l_pos hl)).injOn ht hs (hr'.trans hr.symm)) rfl

/-! Outward-rounded integer bounds. -/

open Fixed

private lemma hThree : Holds 3 3 := by change Holds (Box.lit 3) _; simpa using Holds.num 3
private lemma hFour : Holds 4 4 := by change Holds (Box.lit 4) _; simpa using Holds.num 4
private lemma hSix : Holds 6 6 := by change Holds (Box.lit 6) _; simpa using Holds.num 6

private def sBox : Box := ⟨15095585984 * 10^15, 15095585986 * 10^15, true⟩
private def lBox : Box := ⟨688616081062 * 10^15, 688616081064 * 10^15, true⟩
private def vBox : Box := ⟨688616 * 10^21, 6942232 * 10^20, true⟩
private def alphaBox : Box := ⟨144178459 * 10^17, 144178463 * 10^17, true⟩

private lemma hold_s₀ : Holds ⟨15095585984 * 10^15, 15095585984 * 10^15, true⟩ s₀ := by
  intro _
  norm_num [s₀, S]

private lemma hold_s (hs : s ∈ Icc s₀ s₁) : Holds sBox s := by
  unfold sBox
  exact Holds.input _ _ hs (by norm_num [s₀, S]) (by norm_num [s₁, S])

private lemma hold_l (hl : l ∈ Icc l₀ l₁) : Holds lBox l := by
  unfold lBox
  exact Holds.input _ _ hl (by norm_num [l₀, S]) (by norm_num [l₁, S])

private def dGaussBox (a b : Box) : Box := a * (b * a).exp

private lemma hold_dGauss {a b : Box} (hs : Holds a s) (hl : Holds b l) :
    Holds (dGaussBox a b) (s * gaussian l s) := hs.mul (hl.mul hs).exp

private def dGapBox (a b : Box) : Box :=
  4 * dGaussBox (-a) b + 4 * dGaussBox (a.pow 2) b +
    2 * dGaussBox (2 * a.pow 2 - 1) b -
    3 * dGaussBox (-(1/2)) b - dGaussBox (-1) b

private def dRadialBox (a b : Box) : Box :=
  dGaussBox (-a) b - 2*a * (dGaussBox (a.pow 2) b + dGaussBox (2 * a.pow 2 - 1) b)

private lemma hold_dGap {a b : Box} (hs : Holds a s) (hl : Holds b l) :
    Holds (dGapBox a b) (deriv (fun x => gap x (square s)) l) := by
  rw [gap_deriv]
  have h₁ := hFour.mul (hold_dGauss hs.neg hl)
  have h₂ := hFour.mul (hold_dGauss (hs.pow 2) hl)
  have h₃ := Holds.two.mul (hold_dGauss ((Holds.two.mul (hs.pow 2)).sub Holds.one) hl)
  have h₄ := hThree.mul (hold_dGauss (Holds.one.div Holds.two).neg hl)
  exact (((h₁.add h₂).add h₃).sub h₄).sub (hold_dGauss Holds.one.neg hl)

private lemma hold_dRadial {a b : Box} (hs : Holds a s) (hl : Holds b l) :
    Holds (dRadialBox a b) (deriv (radial s) l) := by
  rw [radial_deriv]
  have h₁ := hold_dGauss (hs.pow 2) hl
  have h₂ := hold_dGauss ((Holds.two.mul (hs.pow 2)).sub Holds.one) hl
  exact (hold_dGauss hs.neg hl).sub ((Holds.two.mul hs).mul (h₁.add h₂))

private lemma trial_neg (hs : s ∈ Icc s₀ s₁) (v : ℝ)
    (hv : v ∈ Icc (688616/100000) (6942232/1000000)) :
    deriv (fun x => gap x (square s)) v < 0 := by
  have hv' : Holds vBox v := by
    unfold vBox
    exact Holds.input _ _ hv (by norm_num [S]) (by norm_num [S])
  exact (hold_dGap (hold_s hs) hv').negative (by decide +kernel)

private lemma enclose {a b : Box} {x : ℝ} (h : Holds a x)
    (hcheck : (a.ok && decide (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)) = true) : Holds b x := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  exact fun _ => ⟨(Int.cast_le.mpr hcheck.2.1).trans (h hcheck.1).1,
    (h hcheck.1).2.trans (Int.cast_le.mpr hcheck.2.2)⟩

private lemma hold_alpha (hs : s ∈ Icc s₀ s₁) (hl : l ∈ Icc l₀ l₁) :
    Holds alphaBox (squareAlpha s l) := by
  have a := hold_s hs
  have b := hold_l hl
  exact enclose ((hold_dGap a b).div (b.mul (hold_dRadial a b))) (by decide +kernel)

/-! Brackets for the radial root and signs at the two exponent endpoints. -/

private def radialBox (a b : Box) : Box :=
  (b * -a).exp - 2*a*((b * a.pow 2).exp + (b*(2*a.pow 2-1)).exp)

private lemma hold_radial {a b : Box} (hs : Holds a s) (hl : Holds b l) :
    Holds (radialBox a b) (radial s l) :=
  (hl.mul hs.neg).exp.sub ((Holds.two.mul hs).mul
    ((hl.mul (hs.pow 2)).exp.add (hl.mul ((Holds.two.mul (hs.pow 2)).sub Holds.one)).exp))

private def gapBox (a b : Box) : Box :=
  4 * (b * -a).exp + 4 * (b * a.pow 2).exp + 2 * (b * (2*a.pow 2-1)).exp -
    6 - 3 * (b * -(1/2)).exp - (b * -1).exp

private lemma hold_gap {a b : Box} (hs : Holds a s) (hl : Holds b l) :
    Holds (gapBox a b) (gap l (square s)) := by
  rw [gap_square]
  exact (((((hFour.mul (hl.mul hs.neg).exp).add (hFour.mul (hl.mul (hs.pow 2)).exp)).add
    (Holds.two.mul (hl.mul ((Holds.two.mul (hs.pow 2)).sub Holds.one)).exp)).sub hSix).sub
    (hThree.mul (hl.mul (Holds.one.div Holds.two).neg).exp)).sub (hl.mul Holds.one.neg).exp

private def sa : ℝ := 1509558598492817 / 10^16
private def sb : ℝ := 1509558598492819 / 10^16

/-- At the lower exponent a narrow bracket removes the dependency error
in the gap. For the upper exponent one trial depth suffices. -/
private lemma endpoints : 0 < radial sa l₀ ∧ radial sb l₀ < 0 ∧
    (∀ s ∈ Icc sa sb, 0 < gap l₀ (square s)) ∧ gap l₁ (square s₀) < 0 := by
  have h₀ : Holds ⟨688616081062 * 10^15, 688616081062 * 10^15, true⟩ l₀ := by
    intro _; norm_num [l₀, S]
  have h₁ : Holds ⟨688616081064 * 10^15, 688616081064 * 10^15, true⟩ l₁ := by
    intro _; norm_num [l₁, S]
  have ha : Holds ⟨1509558598492817 * 10^10, 1509558598492817 * 10^10, true⟩ sa := by
    intro _; norm_num [sa, S]
  have hb : Holds ⟨1509558598492819 * 10^10, 1509558598492819 * 10^10, true⟩ sb := by
    intro _; norm_num [sb, S]
  refine ⟨(hold_radial ha h₀).positive (by decide +kernel),
    (hold_radial hb h₀).negative (by decide +kernel), ?_,
    (hold_gap hold_s₀ h₁).negative (by decide +kernel)⟩
  intro t ht
  have hbnd := Holds.input (1509558598492817 * 10^10) (1509558598492819 * 10^10) ht
    (by norm_num [sa, S]) (by norm_num [sb, S])
  exact (hold_gap hbnd h₀).positive (by decide +kernel)

private lemma roots (l : ℝ) (hl : l ∈ Icc l₀ l₁) : ∃ s ∈ Icc s₀ s₁, radial s l = 0 := by
  have hb : Holds ⟨15095585986 * 10^15, 15095585986 * 10^15, true⟩ s₁ := by
    intro _
    norm_num [s₁, S]
  exact radial_zero s_le ((hold_radial hold_s₀ (hold_l hl)).positive (by decide +kernel))
    ((hold_radial hb (hold_l hl)).negative (by decide +kernel))

private lemma critical : ∃! q : Param, squareCritical q.1 q.2 := by
  obtain ⟨ha, hb, hg, hu⟩ := endpoints
  apply critical_unique roots _ hu
  · intro s hs v hv
    exact trial_neg hs v (Icc_subset_Icc (by norm_num [l₀]) (by norm_num [l₁]) hv)
  · obtain ⟨s, hs, hr⟩ := radial_zero (by norm_num [sa, sb] : sa ≤ sb) ha hb
    have ht : s ∈ Icc s₀ s₁ :=
      Icc_subset_Icc (by norm_num [s₀, sa]) (by norm_num [s₁, sb]) hs
    rw [minGap_eq (l_pos (left_mem_Icc.mpr l_le)) ht hr]
    exact hg s hs

/-! Finite support signs and the two starting inequalities for the tail. -/

private def coeffBox (n : ℕ) : Box :=
  let u := 1-sBox
  let v := 1+sBox.pow 2
  let w := 2*sBox.pow 2
  let m := 4 * u.pow n + 4 * v.pow n + 2 * w.pow n - 6 - 3 * (1/2 : Box).pow n
  let r := u.pow (n-1) - 2*sBox * (v.pow (n-1) + w.pow (n-1))
  m - alphaBox * Box.lit n * r

private lemma hold_coeff (hs : Holds sBox s) (ha : Holds alphaBox (squareAlpha s l))
    {n : ℕ} (hn : 1 ≤ n) :
    Holds (coeffBox n) (shiftedMoment n (square s) - squareAlpha s l * n * radialMoment n s) := by
  rw [moment_square hn]
  have u := Holds.one.sub hs
  have v := Holds.one.add (hs.pow 2)
  have w := Holds.two.mul (hs.pow 2)
  have m := ((((hFour.mul (u.pow n)).add (hFour.mul (v.pow n))).add
    (Holds.two.mul (w.pow n))).sub hSix).sub (hThree.mul ((Holds.one.div Holds.two).pow n))
  have r := (u.pow (n-1)).sub ((Holds.two.mul hs).mul ((v.pow (n-1)).add (w.pow (n-1))))
  exact m.sub ((ha.mul (Holds.num n)).mul r)

private def signOK (n : ℕ) : Bool :=
  if 6 ≤ n ∧ n ≤ 10 then (coeffBox n).neg else (coeffBox n).pos

private lemma signs : ∀ i : Fin 20, 1 ≤ i.val → signOK i.val = true := by
  decide +kernel

private lemma calibration (hs : s ∈ Icc s₀ s₁) (hl : l ∈ Icc l₀ l₁) :
    SquareCalibration s l := by
  have a := hold_s hs
  have b := hold_alpha hs hl
  refine ⟨b.positive (by decide +kernel), ?_, ?_, ?_, ?_, trial_neg hs⟩
  · have d : Holds ⟨3739 * 10^22, 3739 * 10^22, true⟩ (3739/10000) := by
      intro _
      norm_num [S]
    exact d.lt ((Holds.two.mul a).add (b.div Holds.two)) (by decide +kernel)
  · intro n hn hu
    have hc := hold_coeff a b hn
    have hcheck : signOK n = true := signs ⟨n, Nat.lt_succ_of_le hu⟩ hn
    unfold signOK at hcheck
    dsimp only
    split <;> rename_i h
    · exact hc.negative (by rwa [ite_eq_left h] at hcheck)
    · exact hc.positive (by rwa [ite_eq_right h] at hcheck)
  · exact (hSix.add (hThree.mul ((Holds.one.div Holds.two).pow 20))).lt
      (hFour.mul ((Holds.one.add (a.pow 2)).pow 20)) (by decide +kernel)
  · exact Holds.one.lt ((Holds.two.mul a).mul
      (((Holds.one.add (a.pow 2)).div (Holds.one.sub a)).pow 19)) (by decide +kernel)

end N01

theorem n01 : FivePointMonotone.PhaseDiagram.Domain.n01Spec :=
  ⟨N01.critical, fun _ _ h => N01.calibration h.1 h.2.1⟩

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain
