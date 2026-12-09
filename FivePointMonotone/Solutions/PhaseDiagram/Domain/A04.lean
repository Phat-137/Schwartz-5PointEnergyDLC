import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FinCases

open FivePointMonotone.PhaseDiagram.Domain Set

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.A04

/-- On the interval (0, R), R = x + 1, the differentiated terms are bounded
by the absolute values of the original terms at 2R. Multiply the differentiated
series by x to obtain the first moment of the coefficients at a double root. -/
private lemma first_moment {F : ℝ → ℝ} {a : ℕ → ℝ} {x : ℝ}
    (hs : ∀ t, HasSum (fun n : ℕ => a n * t ^ n) (F t)) (hx : 0 < x)
    (hd : deriv F x = 0) : HasSum (fun n : ℕ => a n * x ^ n * (n : ℝ)) 0 := by
  let R := x + 1
  have hR : 1 ≤ R := by unfold R; linarith
  have hxR : x ∈ Ioo 0 R := ⟨hx, by unfold R; linarith⟩
  let g' (n : ℕ) (y : ℝ) := a n * ((n : ℝ) * y ^ (n - 1))
  have hu := (hs (2 * R)).summable.norm
  have bound (n : ℕ) (y : ℝ) (hy : y ∈ Ioo 0 R) : ‖g' n y‖ ≤ ‖a n * (2 * R) ^ n‖ := by
    have hn : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have hp : y ^ (n - 1) ≤ R ^ n :=
      (pow_le_pow_left₀ hy.1.le hy.2.le _).trans (pow_le_pow_right₀ hR (Nat.sub_le _ _))
    simp only [g', norm_mul, norm_pow, Real.norm_natCast, Real.norm_of_nonneg hy.1.le,
      Real.norm_of_nonneg (show 0 ≤ R by linarith), Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
      mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hn hp (pow_nonneg hy.1.le _) (by positivity))
      (norm_nonneg _)
  have hder := hasDerivAt_tsum_of_isPreconnected
    (g := fun n y => a n * y ^ n) (g' := g') hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => (hasDerivAt_pow n y).const_mul (a n)) bound hxR (hs x).summable hxR
  have heq : (fun t => ∑' n, a n * t ^ n) = F := funext fun t => (hs t).tsum_eq
  rw [heq] at hder
  have hsum : HasSum (fun n => g' n x) 0 := by
    rw [← hd, hder.deriv]
    exact (Summable.of_norm_bounded hu fun n => bound n x hxR).hasSum
  have hm := hsum.mul_right x
  rw [zero_mul] at hm
  apply hm.congr_fun
  rintro (_ | n)
  · simp [g']
  · simp only [g', Nat.succ_sub_one, pow_succ]
    ring

/-- A strictly convex geometric sequence has strictly increasing secant slopes. -/
private lemma geometric_slopes {q : ℝ} (hq : 0 < q) (hne : q ≠ 1)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    (q ^ j - q ^ i) * ((k : ℝ) - j) < (q ^ k - q ^ j) * ((j : ℝ) - i) := by
  have hlog : Real.log q ≠ 0 := Real.log_ne_zero.mpr ⟨hq.ne', hne, by linarith⟩
  have hc : StrictConvexOn ℝ univ (fun s : ℝ => Real.exp (s * Real.log q)) := by
    refine ⟨convex_univ, ?_⟩
    intro u _ v _ huv a b ha hb hab
    have huv' : u * Real.log q ≠ v * Real.log q :=
      fun h => huv (mul_right_cancel₀ hlog h)
    simp only [smul_eq_mul, add_mul, mul_assoc]
    exact strictConvexOn_exp.2 (mem_univ _) (mem_univ _) huv' ha hb hab
  have h₁ : (i : ℝ) < j := by exact_mod_cast hij
  have h₂ : (j : ℝ) < k := by exact_mod_cast hjk
  have h := hc.slope_strict_mono_adjacent (mem_univ _) (mem_univ _) h₁ h₂
  rw [div_lt_div_iff₀ (sub_pos.mpr h₁) (sub_pos.mpr h₂)] at h
  simpa only [Real.exp_nat_mul, Real.exp_log hq] using h

private lemma shifted_moment {b : ℕ → ℝ} (h₀ : HasSum b 0)
    (h₁ : HasSum (fun n => b n * (n : ℝ)) 0) (c : ℕ) :
    HasSum (fun n => b n * ((c : ℝ) - n)) 0 := by
  simpa only [mul_sub, zero_mul, sub_zero] using (h₀.mul_right (c : ℝ)).sub h₁

private lemma sum_pos {f : ℕ → ℝ} {s : ℝ} {j : ℕ} (hs : HasSum f s)
    (hj : 0 < f j) (hn : ∀ n, 0 ≤ f n) : 0 < s :=
  hasSum_lt (f := fun _ => (0 : ℝ)) (i := j) hn hj hasSum_zero hs

/-- The two vanishing moments force both changes of sign. The first negative
coefficient and the first subsequent positive coefficient delimit the blocks. -/
private lemma sign_blocks {a : ℕ → ℝ} {j : ℕ} {x : ℝ}
    (hz : ∀ i < j, a i = 0) (hj : 0 < a j) (hc : ¬ MoreThanSignChanges a 2)
    (hx : 0 < x) (h₀ : HasSum (fun n => a n * x ^ n) 0)
    (h₁ : HasSum (fun n => a n * x ^ n * (n : ℝ)) 0) :
    ∃ m k : ℕ, j < m ∧ m < k ∧ (∀ n < m, 0 ≤ a n) ∧
      (∀ n, m < n → n < k → a n ≤ 0) ∧ (∀ n, k < n → 0 ≤ a n) := by
  have hjx := mul_pos hj (pow_pos hx j)
  have hex : ∃ n, a n < 0 := by
    by_contra! h
    exact lt_irrefl _ (sum_pos h₀ (j := j) hjx fun n => mul_nonneg (h n) (pow_pos hx n).le)
  let m := Nat.find hex
  have hm : a m < 0 := Nat.find_spec hex
  have hpre (n : ℕ) (hn : n < m) : 0 ≤ a n := not_lt.mp (Nat.find_min hex hn)
  have hjm : j < m := by
    rcases lt_trichotomy j m with h | h | h
    · exact h
    · exact (hm.not_ge (h ▸ hj.le)).elim
    · exact (hm.ne (hz m h)).elim
  have hex' : ∃ n, m < n ∧ 0 < a n := by
    by_contra! h
    have hsum := shifted_moment h₀ h₁ m
    refine lt_irrefl _ (sum_pos hsum (j := j)
      (mul_pos hjx (sub_pos.mpr (by exact_mod_cast hjm))) ?_)
    intro n
    rcases lt_trichotomy n m with hn | rfl | hn
    · exact mul_nonneg (mul_nonneg (hpre n hn) (pow_pos hx n).le)
        (sub_nonneg.mpr (by exact_mod_cast hn.le))
    · simp
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (h n hn) (pow_pos hx n).le)
        (sub_nonpos.mpr (by exact_mod_cast hn.le))
  let k := Nat.find hex'
  obtain ⟨hmk, hk⟩ : m < k ∧ 0 < a k := Nat.find_spec hex'
  refine ⟨m, k, hjm, hmk, hpre, fun n hmn hnk => ?_, fun n hkn => ?_⟩
  · exact not_lt.mp fun hp => Nat.find_min hex' hnk ⟨hmn, hp⟩
  · by_contra! hn
    apply hc
    refine ⟨![j, m, k, n], Fin.strictMono_iff_lt_succ.mpr ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hjm
      · exact hmk
      · exact hkn
    · intro i
      fin_cases i
      · exact mul_neg_of_pos_of_neg hj hm
      · exact mul_neg_of_neg_of_pos hm hk
      · exact mul_neg_of_pos_of_neg hk hn

/-- Subtract the secant through m and k from the geometric sequence q^n.
After clearing the positive denominator, its residual has signs +, −, +.
The affine correction sums to zero by the two moment identities. -/
private lemma power_series_support : PowerSeriesSupport := by
  intro F a j x hs hz hj hc hx hF hd
  have h₀ := hs x
  rw [hF] at h₀
  have h₁ := first_moment hs hx hd
  obtain ⟨m, k, hjm, hmk, hpre, hmid, hpost⟩ := sign_blocks hz hj hc hx h₀ h₁
  intro t ht
  by_cases htx : t = x
  · subst t
    simp [hF]
  let q := t / x
  have hq : 0 < q := div_pos ht hx
  have hne : q ≠ 1 := mt (div_eq_one_iff_eq hx.ne').mp htx
  let D (n : ℕ) := ((k : ℝ) - m) * q ^ n - ((k : ℝ) - n) * q ^ m - ((n : ℝ) - m) * q ^ k
  have hmom := shifted_moment h₀ h₁
  have hsum : HasSum (fun n => a n * x ^ n * D n) (((k : ℝ) - m) * F t) := by
    have h := (((hs t).mul_left ((k : ℝ) - m)).sub ((hmom k).mul_right (q ^ m))).add
      ((hmom m).mul_right (q ^ k))
    simp only [zero_mul, sub_zero, add_zero] at h
    apply h.congr_fun
    intro n
    have hpow : t ^ n = x ^ n * q ^ n := by
      rw [← mul_pow, show x * q = t from mul_div_cancel₀ t hx.ne']
    unfold D
    rw [hpow]
    ring
  have hleft (n : ℕ) (hn : n < m) : 0 < D n := by
    unfold D
    linarith only [geometric_slopes hq hne hn hmk]
  have hpos : 0 < F t := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr (by exact_mod_cast hmk.le) :
      0 ≤ (k : ℝ) - m)
    refine sum_pos hsum (j := j) (mul_pos (mul_pos hj (pow_pos hx j)) (hleft j hjm)) ?_
    intro n
    rcases lt_trichotomy n m with hnm | rfl | hmn
    · exact mul_nonneg (mul_nonneg (hpre n hnm) (pow_pos hx n).le) (hleft n hnm).le
    · simp [D]
    rcases lt_trichotomy n k with hnk | rfl | hkn
    · refine mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (hmid n hmn hnk) (pow_pos hx n).le) ?_
      unfold D
      linarith only [geometric_slopes hq hne hmn hnk]
    · simp [D]
    · refine mul_nonneg (mul_nonneg (hpost n hkn) (pow_pos hx n).le) ?_
      unfold D
      linarith only [geometric_slopes hq hne hmk hkn]
  exact ⟨hpos.le, iff_of_false hpos.ne' htx⟩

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

private lemma exp_four_term : ExponentialFourTermZeros := by
  intro c u hu hc
  let A (i : Fin 4) (x : ℝ) := c i * Real.exp (u i * x)
  let B (i : Fin 4) (x : ℝ) := (u i - u 0) * A i x
  let C (i : Fin 4) (x : ℝ) := (u i - u 1) * B i x
  let D (x : ℝ) := (u 3 - u 2) * C 3 x
  let F (x : ℝ) := ∑ i, A i x
  let G (x : ℝ) := B 1 x + B 2 x + B 3 x
  let H (x : ℝ) := C 2 x + C 3 x
  have hA (i : Fin 4) (x : ℝ) : HasDerivAt (A i) (u i * A i x) x := by
    convert (((hasDerivAt_id' x).const_mul (u i)).exp.const_mul (c i)) using 1
    unfold A
    ring
  have hB (i : Fin 4) (x : ℝ) : HasDerivAt (B i) (u i * B i x) x := by
    convert (hA i x).const_mul (u i - u 0) using 1
    unfold B
    ring
  have hC (i : Fin 4) (x : ℝ) : HasDerivAt (C i) (u i * C i x) x := by
    convert (hB i x).const_mul (u i - u 1) using 1
    unfold C
    ring
  have hF (x : ℝ) : HasDerivAt F (G x + u 0 * F x) x := by
    simp only [F, Fin.sum_univ_four]
    convert (((hA 0 x).add (hA 1 x)).add (hA 2 x)).add (hA 3 x) using 1
    unfold G B
    ring
  have hG (x : ℝ) : HasDerivAt G (H x + u 1 * G x) x := by
    convert ((hB 1 x).add (hB 2 x)).add (hB 3 x) using 1
    unfold H G C
    ring
  have hH (x : ℝ) : HasDerivAt H (D x + u 2 * H x) x := by
    convert (hC 2 x).add (hC 3 x) using 1
    unfold D H
    ring
  have hD (x : ℝ) : D x ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hu (show (2 : Fin 4) < 3 by decide)).ne')
      (mul_ne_zero (sub_ne_zero.mpr (hu (show (1 : Fin 4) < 3 by decide)).ne')
      (mul_ne_zero (sub_ne_zero.mpr (hu (show (0 : Fin 4) < 3 by decide)).ne')
        (mul_ne_zero (hc 3) (Real.exp_ne_zero _))))
  have hthree : ∀ a b c, a < b → b < c → G a = 0 → G b = 0 → G c = 0 → False := by
    intro a b c hab hbc ha hb hc
    obtain ⟨s, hs, hs0⟩ := between_zeros hG hab ha hb
    obtain ⟨t, ht, ht0⟩ := between_zeros hG hbc hb hc
    obtain ⟨x, _, hx⟩ := between_zeros hH (hs.2.trans ht.1) hs0 ht0
    exact hD x hx
  exact fun _ _ _ => three_simple hF hthree

end FivePointMonotone.Solutions.PhaseDiagram.Domain.A04

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

/-- The two zero criteria of R04, specialized to the hypotheses of PD-A04. -/
theorem a04 : a04Spec := ⟨A04.power_series_support, A04.exp_four_term⟩

end FivePointMonotone.Solutions.PhaseDiagram.Domain
