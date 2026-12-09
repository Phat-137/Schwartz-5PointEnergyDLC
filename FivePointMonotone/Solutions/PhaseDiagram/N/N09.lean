import FivePointMonotone.TaskStatements.PhaseDiagram.Phases
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace FivePointMonotone.Solutions.PhaseDiagram.N

open FivePointMonotone.Foundation FivePointMonotone.PhaseDiagram.Phases Set

noncomputable section

variable {n : ℕ} {s : Scales n} {c : Weights n} {i : Index n}

/-! ### The gradient and its derivative along an arbitrary path -/

private def grad (g : ℝ → ℝ) (a b : ℝ) : ℝ :=
  -2 * g (-a) + 4 * b * g (a * b) + 4 * a * g (2 * a ^ 2 - 1)

private def diagonal (g h : ℝ → ℝ) (a b : ℝ) : ℝ :=
  2 * h (-a) + 4 * b ^ 2 * h (a * b) +
    4 * g (2 * a ^ 2 - 1) + 16 * a ^ 2 * h (2 * a ^ 2 - 1)

private def mixed (g h : ℝ → ℝ) (a b : ℝ) : ℝ :=
  4 * g (a * b) + 4 * (a * b) * h (a * b)

private def form (g h : ℝ → ℝ) (a b u v : ℝ) : ℝ :=
  diagonal g h a b * u ^ 2 + 2 * mixed g h a b * u * v + diagonal g h b a * v ^ 2

section Calculus

variable {f g h A B : ℝ → ℝ} {t u v : ℝ}

private lemma energy_deriv (hf : ∀ x, HasDerivAt f (g x) x)
    (ha : HasDerivAt A u t) (hb : HasDerivAt B v t) :
    HasDerivAt (fun x => depthEnergy f (A x) (B x))
      (grad g (A t) (B t) * u + grad g (B t) (A t) * v) t := by
  have comp {a : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt a d t) :
      HasDerivAt (fun x => f (a x)) (g (a t) * d) t := (hf _).comp t hd
  have d₁ := (comp ha.fun_neg).const_mul 2
  have d₂ := (comp hb.fun_neg).const_mul 2
  have d₃ := (comp (ha.mul hb)).const_mul 4
  have d₄ := comp (((ha.pow 2).const_mul 2).sub_const 1)
  have d₅ := comp (((hb.pow 2).const_mul 2).sub_const 1)
  refine ((((d₁.fun_add d₂).fun_add d₃).fun_add d₄).fun_add d₅).congr_deriv ?_
  simp only [grad, Pi.mul_apply, Pi.pow_apply, mul_comm (B t) (A t)]
  ring

private lemma partials (hf : ∀ x, HasDerivAt f (g x) x) :
    partialA (familyEnergy f) = (fun p => grad g p.1 p.2) ∧
    partialB (familyEnergy f) = (fun p => grad g p.2 p.1) := by
  constructor <;> funext p
  · simpa only [partialA, familyEnergy, mul_one, mul_zero, add_zero] using
      (energy_deriv hf (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2)).deriv
  · simpa only [partialB, familyEnergy, mul_one, mul_zero, zero_add] using
      (energy_deriv hf (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2)).deriv

private lemma grad_deriv (hg : ∀ x, HasDerivAt g (h x) x)
    (ha : HasDerivAt A u t) (hb : HasDerivAt B v t) :
    HasDerivAt (fun x => grad g (A x) (B x))
      (diagonal g h (A t) (B t) * u + mixed g h (A t) (B t) * v) t := by
  have comp {a : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt a d t) :
      HasDerivAt (fun x => g (a x)) (h (a t) * d) t := (hg _).comp t hd
  have d₁ := (comp ha.fun_neg).const_mul (-2)
  have d₂ := (hb.const_mul 4).mul (comp (ha.mul hb))
  have d₃ := (ha.const_mul 4).mul (comp (((ha.pow 2).const_mul 2).sub_const 1))
  refine ((d₁.fun_add d₂).fun_add d₃).congr_deriv ?_
  simp only [diagonal, mixed, Pi.mul_apply, Pi.pow_apply]
  ring

private lemma along_deriv (hg : ∀ x, HasDerivAt g (h x) x)
    (ha : HasDerivAt A u t) (hb : HasDerivAt B v t) :
    HasDerivAt (fun x => grad g (A x) (B x) * u + grad g (B x) (A x) * v)
      (form g h (A t) (B t) u v) t := by
  refine (((grad_deriv hg ha hb).mul_const u).fun_add
    ((grad_deriv hg hb ha).mul_const v)).congr_deriv ?_
  simp only [form, mixed, mul_comm (B t) (A t)]
  ring

private lemma hessian_of_form (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (h x) x) (p : DepthPair)
    (hpos : ∀ u v, (u, v) ≠ (0, 0) → 0 < form g h p.1 p.2 u v) :
    PositiveHessian (familyEnergy f) p := by
  intro u v huv
  rw [(partials hf).1, (partials hf).2]
  have da := grad_deriv hg (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2)
  have db := grad_deriv hg (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2)
  have dc := grad_deriv hg (hasDerivAt_id' p.2) (hasDerivAt_const p.2 p.1)
  simp only [partialA, partialB, da.deriv, db.deriv, dc.deriv, mul_one, mul_zero,
    add_zero, zero_add]
  exact hpos u v huv

end Calculus

/-! ### The first two moments of the exponential mixture -/

private def moment (s : Scales n) (c : Weights n) (k : ℕ) (t : ℝ) : ℝ :=
  bigExponent s ^ k * Real.exp (bigExponent s * t) +
    (∑ j, low s j ^ k * Real.exp (low s j * t)) +
    ∑ j, coefficient c j * (high s j ^ k * Real.exp (high s j * t))

private lemma moment_deriv (s : Scales n) (c : Weights n) (k : ℕ) (t : ℝ) :
    HasDerivAt (moment s c k) (moment s c (k + 1) t) t := by
  have term (l : ℝ) : HasDerivAt (fun u => l ^ k * Real.exp (l * u))
      (l ^ (k + 1) * Real.exp (l * t)) t := by
    refine (((hasDerivAt_id' t).const_mul l).exp.const_mul (l ^ k)).congr_deriv ?_
    rw [pow_succ]
    ring
  unfold moment
  refine ((term _).fun_add (HasDerivAt.fun_sum ?_)).fun_add (HasDerivAt.fun_sum ?_)
  · exact fun j _ => term (low s j)
  · exact fun j _ => (term (high s j)).const_mul (coefficient c j)

private lemma mixture_deriv (s : Scales n) (c : Weights n) (t : ℝ) :
    HasDerivAt (mixture s c) (moment s c 1 t) t := by
  have h₀ : mixture s c = moment s c 0 := by funext x; simp [moment, mixture]
  rw [h₀]
  exact moment_deriv s c 0 t

private lemma coeff_lower (hc : c ∈ weightBox n) (j : Index n) :
    9 / 10 ≤ coefficient c j := by
  unfold coefficient
  split
  · exact (hc _).1
  · norm_num

private lemma coeff_pos (hc : c ∈ weightBox n) (j : Index n) :
    0 < coefficient c j :=
  lt_of_lt_of_le (by norm_num) (coeff_lower hc j)

private lemma high_pos (s : Scales n) (j : Index n) : 0 < high s j := by
  have hb : 0 < s.beta j := by linarith only [(s.beta_mem j).1]
  unfold high baseHigh base
  positivity

private lemma low_pos (s : Scales n) (j : Index n) : 0 < low s j := by
  have ha : 0 < s.alpha j := by linarith only [(s.alpha_mem j).1]
  unfold low baseLow base
  positivity

private lemma moment_nonneg (s : Scales n) (hc : c ∈ weightBox n) (k : ℕ) (t : ℝ) :
    0 ≤ moment s c k t := by
  have hM : 0 < bigExponent s := by unfold bigExponent base; positivity
  refine add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_))
    (Finset.sum_nonneg fun j _ => ?_)
  · have := low_pos s j
    positivity
  · have := high_pos s j
    have := coeff_pos hc j
    positivity

private lemma matching_terms (s : Scales n) (hc : c ∈ weightBox n) (j : Index n) (t : ℝ) :
    (9 / 10) * (high s j ^ 2 * Real.exp (high s j * t)) ≤ moment s c 2 t ∧
    (9 / 10) * (low s j ^ 2 * Real.exp (low s j * t)) ≤ moment s c 2 t := by
  have lo (k : Index n) (_ : k ∈ Finset.univ) :
      0 ≤ low s k ^ 2 * Real.exp (low s k * t) := by positivity
  have hi (k : Index n) (_ : k ∈ Finset.univ) :
      0 ≤ coefficient c k * (high s k ^ 2 * Real.exp (high s k * t)) := by
    have := coeff_pos hc k
    positivity
  unfold moment
  constructor
  · exact (mul_le_mul_of_nonneg_right (coeff_lower hc j) (by positivity)).trans
      ((Finset.single_le_sum hi (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left (add_nonneg (by positivity) (Finset.sum_nonneg lo))))
  · exact (mul_le_of_le_one_left (lo j (Finset.mem_univ j)) (by norm_num)).trans
      ((Finset.single_le_sum lo (Finset.mem_univ j)).trans
        ((le_add_of_nonneg_left (by positivity)).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg hi))))

/-! ### Bounds on the scaled rectangle -/

private lemma base_bounds (hs : ScaleEstimates s c) :
    4 * s.r ≤ base s ∧ 32 * s.r ^ 2 ≤ base s := by
  have hr : 1 ≤ s.r := by linarith only [s.rLarge]
  have h₃ : s.r ^ 3 ≤ base s :=
    (pow_le_pow_right₀ hr (by decide : 3 ≤ 16)).trans hs.1.le
  have h₂ : 32 * s.r ^ 2 ≤ base s := by
    rw [pow_succ'] at h₃
    exact (mul_le_mul_of_nonneg_right (by linarith only [s.rLarge]) (sq_nonneg _)).trans h₃
  exact ⟨by nlinarith only [hr, h₂], h₂⟩

private lemma product_bound (hs : ScaleEstimates s c) (j : Index n) :
    bigExponent s * base s ≤ 4 * (low s j * high s j) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hprod, _⟩ := hs
  have ha : 0 ≤ s.alpha j := by linarith only [(s.alpha_mem j).1]
  have h := mul_le_mul (s.alpha_mem j).1 (s.beta_mem j).1 (by norm_num) ha
  have hM : 0 ≤ bigExponent s * base s := by unfold bigExponent base; positivity
  rw [hprod]
  linarith only [mul_le_mul_of_nonneg_right h hM]

private lemma located_bounds {x : ℝ} (hx : |x - s.r + Real.log s.r| ≤ 4) :
    x ≤ 2 * s.r ∧ 48 / base s < 2 * (9 / 10) * Real.exp (-x) := by
  have hr : 1 ≤ s.r := by linarith only [s.rLarge]
  have h := (abs_le.mp hx).2
  refine ⟨by linarith only [Real.log_nonneg hr, h, s.rLarge], ?_⟩
  have he : Real.exp 1 ≤ 3 := by
    have h' := (abs_le.mp (Real.abs_exp_sub_one_le (x := 1) (by norm_num))).2
    norm_num at h'
    linarith only [h']
  have he4 : Real.exp 4 ≤ 81 := by
    have h' := pow_le_pow_left₀ (Real.exp_pos _).le he 4
    rw [Real.exp_one_pow] at h'
    norm_num at h'
    exact h'
  have hlow : s.r ≤ 81 * (Real.exp (-x) * base s) := by
    calc
      _ = Real.exp (Real.log s.r) := (Real.exp_log (by linarith only [hr])).symm
      _ ≤ Real.exp (4 + (-x + s.r)) := Real.exp_le_exp.mpr (by linarith only [h])
      _ = Real.exp 4 * (Real.exp (-x) * base s) := by rw [Real.exp_add, Real.exp_add, base]
      _ ≤ _ := mul_le_mul_of_nonneg_right he4 (by unfold base; positivity)
  rw [div_lt_iff₀ (show 0 < base s from Real.exp_pos _)]
  linarith only [hlow, s.rLarge]

private lemma common_exp (hs : ScaleEstimates s c) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : high s i * a ≤ 2 * s.r) (hy : low s i * b ≤ 2 * s.r) :
    Real.exp (bigExponent s * (a * b)) ≤ 2 := by
  have hR : 0 < base s := Real.exp_pos _
  have hM : 0 < bigExponent s := by unfold bigExponent; positivity
  have ht : 0 ≤ bigExponent s * (a * b) := by positivity
  have hsmall : |bigExponent s * (a * b)| ≤ 1 / 2 := by
    rw [abs_of_nonneg ht, ← mul_le_mul_iff_left₀ hR]
    calc
      _ = bigExponent s * base s * (a * b) := by ring
      _ ≤ 4 * (low s i * high s i) * (a * b) :=
        mul_le_mul_of_nonneg_right (product_bound hs i) (mul_nonneg ha hb)
      _ = 4 * ((high s i * a) * (low s i * b)) := by ring
      _ ≤ 4 * ((2 * s.r) * (2 * s.r)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hx hy (mul_nonneg (low_pos s i).le hb) (by linarith only [s.rLarge]))
        (by norm_num)
      _ ≤ _ := by linarith only [(base_bounds hs).2]
  have he := (abs_le.mp (Real.abs_exp_sub_one_le (hsmall.trans (by norm_num)))).2
  linarith only [he, hsmall]

/-- The largest exponent contributes at most 2M. Every other exponent is
at most 2M/R, so the entire remainder contributes at most M. -/
private lemma common_slope (hc : c ∈ weightBox n) (hs : ScaleEstimates s c)
    {t : ℝ} (ht : 0 ≤ t) (he : Real.exp (bigExponent s * t) ≤ 2) :
    moment s c 1 t ≤ 3 * bigExponent s := by
  have hR : 0 < base s := Real.exp_pos _
  have hR' : 2 ≤ base s := by linarith only [(base_bounds hs).1, s.rLarge]
  have hM : 0 < bigExponent s := by unfold bigExponent; positivity
  let d := 4 * bigExponent s / base s
  have hd : 0 ≤ d := by unfold d; positivity
  have small (l : ℝ) (hl : 0 < l) (hlR : l * base s ≤ 2 * bigExponent s) :
      l * Real.exp (l * t) ≤ d := by
    have hlM : l ≤ bigExponent s := by
      linarith only [hlR, mul_le_mul_of_nonneg_left hR' hl.le]
    have hexp := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlM ht)).trans he
    refine (mul_le_mul_of_nonneg_left hexp hl.le).trans ?_
    unfold d
    rw [le_div_iff₀ hR]
    linarith only [hlR]
  have gap (m : ℕ) (x : ℝ) (hx : x ≤ 2) (hm : m + 1 ≤ 8 * (n + 1) + 4) :
      x * base s ^ m * base s ≤ 2 * bigExponent s := by
    rw [mul_assoc, ← pow_succ]
    exact mul_le_mul hx (pow_le_pow_right₀ (by linarith only [hR']) hm)
      (by positivity) (by norm_num)
  have hlo (j : Index n) (_ : j ∈ Finset.univ) :
      low s j * Real.exp (low s j * t) ≤ d :=
    small _ (low_pos s j) (gap _ _ (s.alpha_mem j).2 (by omega))
  have hhi (j : Index n) (_ : j ∈ Finset.univ) :
      coefficient c j * (high s j * Real.exp (high s j * t)) ≤ coefficient c j * d :=
    mul_le_mul_of_nonneg_left
      (small _ (high_pos s j) (gap _ _ (s.beta_mem j).2 (by omega))) (coeff_pos hc j).le
  have herr : totalWeight c * d ≤ bigExponent s := by
    have hw : 4 * totalWeight c ≤ base s := by
      linarith only [hs.2.2.2.1, (base_bounds hs).1]
    unfold d
    rw [← mul_div_assoc, div_le_iff₀ hR]
    linarith only [mul_le_mul_of_nonneg_right hw hM.le]
  simp only [moment, pow_one]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left he hM.le)
    (Finset.sum_le_sum hlo)) (Finset.sum_le_sum hhi)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Index, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul]
  unfold totalWeight at herr
  linarith only [herr, hd]

/-! ### Strict positivity of the quadratic form -/

/-- The second derivative of the cross term splits into a nonnegative
square and the term 8 g(ab) u v. Complete a second square using the latter. -/
private lemma form_pos {g h : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    {a b H L K : ℝ} (hK : 0 ≤ K) (hcross : K * (L * H) = 4 * g (a * b))
    (ha : K * H ^ 2 < 2 * h (-a)) (hb : K * L ^ 2 < 2 * h (-b))
    (u v : ℝ) (huv : (u, v) ≠ (0, 0)) : 0 < form g h a b u v := by
  have main : 0 < (2 * h (-a) - K * H ^ 2) * u ^ 2 +
      (2 * h (-b) - K * L ^ 2) * v ^ 2 := by
    by_cases hu : u = 0
    · have hv : v ≠ 0 := fun hv => huv (Prod.ext hu hv)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr ha).le (sq_nonneg _))
        (mul_pos (sub_pos.mpr hb) (sq_pos_of_ne_zero hv))
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ha) (sq_pos_of_ne_zero hu))
        (mul_nonneg (sub_pos.mpr hb).le (sq_nonneg _))
  have layer (x w : ℝ) :
      0 ≤ (4 * g (2 * x ^ 2 - 1) + 16 * x ^ 2 * h (2 * x ^ 2 - 1)) * w ^ 2 := by
    have := hg (2 * x ^ 2 - 1)
    have := hh (2 * x ^ 2 - 1)
    positivity
  have sq₁ := mul_nonneg hK (sq_nonneg (H * u + L * v))
  have sq₂ := mul_nonneg (hh (a * b)) (sq_nonneg (b * u + a * v))
  simp only [form, diagonal, mixed, mul_comm b a]
  linarith only [main, layer a u, layer b v, sq₁, sq₂, congrArg (fun z => z * u * v) hcross]

private lemma scaled_diag {m a w : ℝ} (hm : 0 < m)
    (hx : |m * a - s.r + Real.log s.r| ≤ 4)
    (hw : (9 / 10) * (m ^ 2 * Real.exp (m * -a)) ≤ w) :
    48 / base s * m ^ 2 < 2 * w := by
  rw [mul_neg] at hw
  linarith only [hw, mul_lt_mul_of_pos_right (located_bounds hx).2 (pow_pos hm 2)]

private lemma rectangle_pos (hc : c ∈ weightBox n) (hs : ScaleEstimates s c)
    {p : DepthPair} (hp : located s i p) (u v : ℝ) (huv : (u, v) ≠ (0, 0)) :
    0 < form (moment s c 1) (moment s c 2) p.1 p.2 u v := by
  have hh := high_pos s i
  have hl := low_pos s i
  have hR : 0 < base s := Real.exp_pos _
  have nonneg {m a : ℝ} (hm : 0 < m) (h : |m * a - s.r + Real.log s.r| ≤ 4) : 0 ≤ a := by
    by_contra! hn
    linarith only [mul_neg_of_pos_of_neg hm hn, (abs_le.mp h).1, hs.2.1, s.rLarge]
  have ha := nonneg hh (a := p.1) hp.1
  have hb := nonneg hl (a := p.2) hp.2
  have he := common_exp hs (i := i) ha hb (located_bounds hp.1).1 (located_bounds hp.2).1
  have hg := common_slope hc hs (mul_nonneg ha hb) he
  let K := 4 * moment s c 1 (p.1 * p.2) / (low s i * high s i)
  have hk : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) (moment_nonneg s hc _ _))
    (mul_pos hl hh).le
  have hk' : K ≤ 48 / base s := by
    unfold K
    rw [div_le_div_iff₀ (mul_pos hl hh) hR]
    linarith only [mul_le_mul_of_nonneg_right hg hR.le, product_bound hs i]
  apply form_pos (moment_nonneg s hc 1) (moment_nonneg s hc 2) hk
    (div_mul_cancel₀ _ (mul_pos hl hh).ne') _ _ u v huv
  · exact (mul_le_mul_of_nonneg_right hk' (sq_nonneg _)).trans_lt
      (scaled_diag hh hp.1 (matching_terms s hc i (-p.1)).1)
  · exact (mul_le_mul_of_nonneg_right hk' (sq_nonneg _)).trans_lt
      (scaled_diag hl hp.2 (matching_terms s hc i (-p.2)).2)

/-! ### Uniqueness and classification of all global minimizers -/

private def chord (x y t : ℝ) : ℝ := x + (y - x) * t

private lemma chord_deriv (x y t : ℝ) : HasDerivAt (chord x y) (y - x) t := by
  unfold chord
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (y - x)).const_add x

private lemma chord_bound {x y m t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : |m * x - s.r + Real.log s.r| ≤ 4) (hy : |m * y - s.r + Real.log s.r| ≤ 4) :
    |m * chord x y t - s.r + Real.log s.r| ≤ 4 := by
  have ht' := sub_nonneg.mpr ht.2
  unfold chord
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hx).1 ht',
      mul_le_mul_of_nonneg_left (abs_le.mp hy).1 ht.1]
  · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hx).2 ht',
      mul_le_mul_of_nonneg_left (abs_le.mp hy).2 ht.1]

/-- The directional derivative vanishes at both stationary points. Rolle's
theorem would give a vanishing quadratic form at an intermediate point. -/
private lemma unique_minimum (hc : c ∈ weightBox n) (hs : ScaleEstimates s c)
    (hloc : StationaryLocation s c) {p q : DepthPair}
    (hp : MinimizesOn (energyAt s c) (region s i) p)
    (hq : MinimizesOn (energyAt s c) (region s i) q) : p = q := by
  obtain ⟨_, _, _, _, hpa, hpb, hpl⟩ := hloc i p hp
  obtain ⟨_, _, _, _, hqa, hqb, hql⟩ := hloc i q hq
  unfold energyAt at hpa hpb hqa hqb
  rw [(partials (mixture_deriv s c)).1] at hpa hqa
  rw [(partials (mixture_deriv s c)).2] at hpb hqb
  by_contra hne
  let u := q.1 - p.1
  let v := q.2 - p.2
  have huv : (u, v) ≠ (0, 0) := by
    intro h
    exact hne (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h)).symm
      (sub_eq_zero.mp (congrArg Prod.snd h)).symm)
  let A := chord p.1 q.1
  let B := chord p.2 q.2
  let D := fun t => grad (moment s c 1) (A t) (B t) * u + grad (moment s c 1) (B t) (A t) * v
  have hd (t : ℝ) : HasDerivAt D (form (moment s c 1) (moment s c 2) (A t) (B t) u v) t :=
    along_deriv (moment_deriv s c 1) (chord_deriv _ _ t) (chord_deriv _ _ t)
  have heq : D 0 = D 1 := by
    simp [D, A, B, chord, hpa, hpb, hqa, hqb]
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_zero zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) heq
  have ht' := Ioo_subset_Icc_self ht
  have hl : located s i (A t, B t) :=
    ⟨chord_bound ht' hpl.1 hql.1, chord_bound ht' hpl.2 hql.2⟩
  exact (rectangle_pos hc hs hl u v huv).ne' ((hd t).deriv.symm.trans he)

theorem n09 : n09Spec := by
  intro n s c hc hs hr hloc
  choose p hp using fun i => (hr.1 i).2
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hint, _, _, _, _, _, hl⟩ := hloc i (p i) (hp i)
    exact ⟨hp i, fun _ hq => unique_minimum hc hs hloc hq (hp i), hint,
      hessian_of_form (mixture_deriv s c) (moment_deriv s c 1) (p i) (rectangle_pos hc hs hl), hl⟩
  · intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (hr.2.1 i j hne) (hp i).1 (hij.symm ▸ (hp j).1)
  · intro q
    constructor
    · intro hq
      obtain ⟨i, hi⟩ : ∃ i, q ∈ region s i := by
        by_contra! hn
        obtain ⟨i, x, hx, hlt⟩ := hr.2.2.2.2 q hq.1 hn
        exact hlt.not_ge (hq.2 x hx.1)
      have hmin : MinimizesOn (energyAt s c) (region s i) q :=
        ⟨hi, fun x hx => hq.2 x hx.1⟩
      have he := unique_minimum hc hs hloc hmin (hp i)
      refine ⟨i, he, fun j => ?_⟩
      rw [← he]
      exact hq.2 _ (hp j).1.1
    · rintro ⟨i, rfl, hi⟩
      refine ⟨(hp i).1.1, fun x hx => ?_⟩
      by_cases hm : ∃ j, x ∈ region s j
      · obtain ⟨j, hj⟩ := hm
        exact (hi j).trans ((hp j).2 x hj)
      · obtain ⟨j, y, hy, hlt⟩ := hr.2.2.2.2 x hx (not_exists.mp hm)
        exact (hi j).trans (((hp j).2 y hy).trans hlt.le)

end

end FivePointMonotone.Solutions.PhaseDiagram.N
