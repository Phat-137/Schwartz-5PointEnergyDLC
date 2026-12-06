import FivePointMonotone.Solutions.Riesz.RZ3
import FivePointMonotone.Solutions.Riesz.RZ15
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds

namespace FivePointMonotone.Solutions.Riesz
open FivePointMonotone FivePointMonotone.Riesz Real Set Filter
open scoped Topology
noncomputable section

namespace Large

/-- A convenient form of the mean value theorem including both endpoints. -/
lemma increasing {f : ℝ → ℝ} {I : Set ℝ} (h : Convex ℝ I)
    (hd : ∀ x ∈ I, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : MonotoneOn f I := by
  apply monotoneOn_of_deriv_nonneg h
  · intro x hx
    obtain ⟨_,h',_⟩ := hd x hx
    exact h'.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨_,h',_⟩ := hd x (interior_subset hx)
    exact h'.differentiableAt.differentiableWithinAt
  intro x hx
  obtain ⟨_,h',he⟩ := hd x (interior_subset hx)
  exact h'.deriv.symm ▸ he

/-- The stationary depth bound becomes a bound on p*x after just one
Bernoulli inequality. The geometric sum is increasing in 1/(1-z). -/
lemma shallow {p z x : ℝ} (hp : 8 ≤ p) (hz : 2/9 < z) (hz' : z < 1) (hx : 0 < x)
    (hb : x < z/((1-z)^(-p)-1)) : p*x < 8/29 := by
  let r := 1-z
  have hr : 0 < r := by unfold r; linarith
  have hu : r < 1 := by unfold r; linarith
  have h₀ := one_lt_rpow_of_pos_of_lt_one_of_neg hr hu (by linarith : -p < 0)
  have h₁ := (lt_div_iff₀ (sub_pos.mpr h₀)).mp hb
  have h₂ : 9/7 ≤ r⁻¹ := by rw [le_inv_comm₀ (by norm_num) hr]; unfold r; linarith
  let S (t : ℝ) := t + t^2 + t^3 + t^4 + t^5 + t^6 + t^7 + t^8
  have hs : 29 ≤ S r⁻¹ := by
    apply le_trans (b := S (9/7)) (by norm_num [S])
    unfold S
    gcongr
  have he : z * S r⁻¹ = (r⁻¹)^8 - 1 := by
    rw [show z = 1-r by unfold r; ring]
    unfold S
    field_simp
    ring
  have hl : z*29 ≤ (r⁻¹)^8-1 := he ▸ mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ z)
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ (r⁻¹)^8-1 by linarith [show 0 ≤ (r⁻¹)^8 by positivity])
    (show 1 ≤ p/8 by linarith)
  have he' : ((r⁻¹)^8)^(p/8) = r^(-p) := by
    rw [← Real.rpow_ofNat r⁻¹ 8,← Real.rpow_mul (by positivity),Real.inv_rpow hr.le,
      ← Real.rpow_neg hr.le]
    ring_nf
  rw [add_sub_cancel,he'] at h
  have ht : x*(p/8*(z*29)) < z := by
    apply lt_of_le_of_lt _ h₁
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ p/8)).trans
      (by linarith only [h])) hx.le
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ z)
  linarith only [ht]

lemma negative_exp {u : ℝ} (hu : 0 ≤ u) :
    1-u+u^2/2-u^3/6 ≤ exp (-u) := by
  let f (t : ℝ) := -((1-t+t^2/2-t^3/6)*exp t)
  have hm : MonotoneOn f (Ici 0) := by
    apply increasing (convex_Ici _)
    intro t ht
    have hd := (((((hasDerivAt_id' t).const_sub 1).add ((hasDerivAt_pow 2 t).div_const 2)).sub
      ((hasDerivAt_pow 3 t).div_const 6)).mul (Real.hasDerivAt_exp t)).neg
    refine ⟨_,hd,?_⟩
    change 0 ≤ t at ht
    norm_num [Pi.sub_apply,Pi.add_apply]
    linarith only [show 0 ≤ t^3*exp t by positivity]
  have h := hm (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr hu) hu
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos u)]
  simpa [f] using h

lemma exp_minor {s p : ℝ} (hp : 0 < p) (hs : 0 < 1+s) :
    exp (-s*p) ≤ (1+s)^(-p) := by
  rw [rpow_def_of_pos hs,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos hs) hp.le]

def kappa : ℝ := 1-8/87+8/49

lemma lower {p x y : ℝ} (hp : 8 ≤ p) (hx : 0 ≤ x) (hy : 2/7 ≤ y)
    (hxy : x ≤ y) (hy' : y ≤ 1/2) (hu : p*x ≤ 8/29) :
    6+2^(-p)+latitudeTerm p y-4*(1/2-y)*(p*x)+kappa*(p*x)^2 ≤ planarEnergy p x y := by
  have hp' : 0 < p := by linarith
  have hu' : 0 ≤ p*x := by positivity
  have h₁ := exp_minor hp' (by linarith : 0 < 1+x)
  rw [neg_mul,mul_comm x p] at h₁
  have h₁ := (negative_exp hu').trans h₁
  have h₂ := rpow_le_rpow_of_nonpos (by nlinarith : 0 < 2*(1-x^2)) (by nlinarith : 2*(1-x^2) ≤ 2)
    (by linarith : -p ≤ 0)
  have h₃ := exp_minor hp' (by nlinarith : 0 < 1+ -(x*y))
  rw [neg_neg,← sub_eq_add_neg] at h₃
  have hy₀ : 0 ≤ y := by linarith
  have h₄ := (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x*y*p) 3).trans h₃
  norm_num [Finset.sum_range_succ,Nat.factorial] at h₄
  have h₅ := mul_le_mul_of_nonneg_right hu (sq_nonneg (p*x))
  have h₆ := mul_le_mul_of_nonneg_right (show (2/7:ℝ)^2 ≤ y^2 by nlinarith) (sq_nonneg (p*x))
  change _ ≤ (2*(1+x)^(-p)+(2*(1-x^2))^(-p))+latitudeTerm p y+4*(1-x*y)^(-p)
  unfold kappa
  linarith only [h₁,h₂,h₄,h₅,h₆]

/-- At exponent eight the two bases have the common factor 1+y.
After cancelling it the numerator has a double zero at y=1/2.
The negative coefficients alone cost less than the constant term,
even on the larger interval [1/4,1/2]. -/
lemma octic {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1/4) :
    3*(2/3:ℝ)^8 + 44/15*v^2 ≤ 2/((3/2-v)^8)+1/((3/2-v)^8*(1+2*v)^8) := by
  have hx : 0 < 3/2-v := by linarith
  have hy : 0 < 1+2*v := by linarith
  have h (n : ℕ) : v^(n+2) ≤ (1/4:ℝ)^n*v^2 := by
    rw [pow_add]
    gcongr
  have g (n : ℕ) : 0 ≤ v^n := by positivity
  have he : 2/((3/2-v)^8)+1/((3/2-v)^8*(1+2*v)^8) =
      (2*(1+2*v)^8+1)/((3/2-v)^8*(1+2*v)^8) := by field_simp
  rw [he,le_div_iff₀ (by positivity)]
  linarith only [g 2, h 1,h 2,g 5,g 6,g 7,h 6,h 7,g 10,g 11,h 10,h 11,g 14,g 15,h 14,g 17,h 16]

lemma eighth {y : ℝ} (hy : 2/7 ≤ y) (hy' : y ≤ 1/2) :
    3*(2/3:ℝ)^8 + 44/15*(1/2-y)^2 ≤ latitudeTerm 8 y := by
  have hu : 0 < 1+y := by linarith
  have hv : 0 < 2*(1-y^2) := by nlinarith
  have h := octic (show 0 ≤ 1/2-y by linarith) (by linarith)
  rw [show 3/2-(1/2-y) = 1+y by ring,← mul_pow,show (1+y)*(1+2*(1/2-y)) = 2*(1-y^2) by ring] at h
  simpa only [latitudeTerm,Real.rpow_eq_pow,Real.rpow_neg hu.le,Real.rpow_neg hv.le,Real.rpow_ofNat,
    div_eq_mul_inv,one_mul] using h

lemma trial : squareEnergy 8 (2/15) + 1/40 < 6 + (2:ℝ)^(-(8:ℝ)) + 3*(2/3:ℝ)^8 := by
  unfold squareEnergy planarEnergy latitudeTerm
  simp only [Real.rpow_eq_pow,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 1+2/15),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2*(1-(2/15)^2)),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 1-2/15*(2/15)),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_ofNat]
  norm_num

/-! Compare exponents at a fixed deep latitude. For the decaying terms
we only need Bernoulli in the ratio of two bases. -/

lemma log_upper {b : ℝ} (hb : 1 ≤ b) : log b ≤ (b-b⁻¹)/2 := by
  rw [← Real.sinh_log (by linarith : 0 < b)]
  exact Real.self_le_sinh_iff.mpr (Real.log_nonneg hb)

lemma log_lower {a : ℝ} (ha : 0 ≤ a) (hu : a < 1) :
    2*a ≤ log (1+a)-log (1-a) := by
  rw [← Real.log_div (by linarith) (by linarith),Real.le_log_iff_exp_le
    (div_pos (by linarith) (by linarith))]
  apply (Real.exp_le_two_add_div_two_sub (by linarith) (by linarith)).trans
  exact le_of_eq (by rw [div_eq_div_iff (by linarith) (by linarith)]; ring)

lemma entropy {a : ℝ} (ha : 0 < a) (hu : a < 1) :
    a^2 ≤ (1+a)*log (1+a)+(1-a)*log (1-a) := by
  let f := fun x : ℝ => (1+x)*log (1+x)+(1-x)*log (1-x)-x^2
  have hm : MonotoneOn f (Icc 0 a) := by
    apply increasing (convex_Icc _ _)
    intro x hx
    have h₁ : 0 < 1+x := by linarith [hx.1]
    have h₂ : 0 < 1-x := by linarith [hx.2]
    have h := (hasDerivAt_id' x).const_add 1
    have g := (hasDerivAt_id' x).const_sub 1
    refine ⟨log (1+x)-log (1-x)-2*x,?_,sub_nonneg.mpr (log_lower hx.1 (hx.2.trans_lt hu))⟩
    unfold f
    convert ((h.fun_mul (h.log h₁.ne')).add (g.fun_mul (g.log h₂.ne'))).sub (hasDerivAt_pow 2 x) using 1
    norm_num
    field_simp
    ring
  have h := hm (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) ha.le
  simpa [f,sub_nonneg] using h

lemma decay {b d p : ℝ} (hp : 8 ≤ p) (hb : 9/7 ≤ b) (hd : b ≤ d) :
    log d*d^(-p) ≤ log b*b^(-p) := by
  have hb₀ : 0 < b := by linarith
  have hd₀ : 0 < d := by linarith
  have he : 1 ≤ d/b := (one_le_div hb₀).mpr hd
  have h₁ : 1 ≤ p*log b := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hb₀)
    rw [Real.log_inv] at h
    have hi : b⁻¹ ≤ 7/9 := (inv_le_comm₀ hb₀ (by norm_num)).mpr (by linarith)
    nlinarith
  have h₂ := one_add_mul_self_le_rpow_one_add (show -1 ≤ d/b-1 by linarith)
    (show 1 ≤ p by linarith)
  rw [add_sub_cancel] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (log_nonneg (by linarith : 1 ≤ b))
  have h₄ := log_le_sub_one_of_pos (div_pos hd₀ hb₀)
  rw [Real.log_div hd₀.ne' hb₀.ne'] at h₄
  have h : log d ≤ log b*(d/b)^p := by
    linarith only [h₃,h₄,mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr he)]
  rw [Real.div_rpow hd₀.le hb₀.le] at h
  rw [Real.rpow_neg hd₀.le,Real.rpow_neg hb₀.le,← div_eq_mul_inv,← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

lemma decay_relative {b d p : ℝ} (hp : 8 ≤ p) (hb : 9/7 ≤ b) (hd : b ≤ d) :
    log d*d^(-p) ≤ (b-b⁻¹)/2 * ((9/7)/b)^8 * (9/7:ℝ)^(-p) := by
  have hb₀ : 0 < b := by linarith
  have h := Real.rpow_le_rpow_of_exponent_ge (div_pos (by norm_num : (0:ℝ) < 9/7) hb₀)
    ((div_le_one hb₀).mpr hb) hp
  rw [Real.rpow_ofNat] at h
  have he : b^(-p) = ((9/7)/b)^p * (9/7:ℝ)^(-p) := by
    rw [Real.div_rpow (by norm_num) hb₀.le,Real.rpow_neg hb₀.le,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 9/7)]
    field_simp
  apply (decay hp hb hd).trans
  rw [he, mul_assoc ((b-b⁻¹)/2)]
  exact mul_le_mul (log_upper (by linarith)) (mul_le_mul_of_nonneg_right h (by positivity))
    (by positivity) ((Real.log_nonneg (by linarith : 1 ≤ b)).trans (log_upper (by linarith)))

lemma deep_decay {p y : ℝ} (hp : 8 ≤ p) (hy : 2/7 ≤ y) (hy' : y ≤ 1/2) :
    log 2 * 2^(-p) + (2*(log (1+y)*(1+y)^(-p)) +
      log (2*(1-y^2))*(2*(1-y^2))^(-p)) ≤ 2/3 * (9/7:ℝ)^(-p) := by
  have h₁ := decay_relative hp (le_refl (9/7:ℝ)) (show 9/7 ≤ 1+y by linarith)
  have h₂ := decay_relative hp (by norm_num : (9/7:ℝ) ≤ 3/2) (show 3/2 ≤ 2*(1-y^2) by nlinarith)
  have h₃ := decay_relative hp (by norm_num : (9/7:ℝ) ≤ 2) le_rfl
  norm_num at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,show 0 < (9/7:ℝ)^(-p) by positivity]

lemma root_upper {p a : ℝ} (hp : 8 ≤ p) (ha : OptimalDepth p a) : a < 1/7 := by
  obtain ⟨ha,ha',he⟩ := ha
  by_contra! h
  have hd := Real.rpow_le_rpow_of_exponent_ge (show 0 < 1-a by linarith)
    (by linarith) (show 9 ≤ p+1 by linarith)
  rw [Real.rpow_ofNat] at hd
  have h₁ : (1-a)^9 ≤ (6/7:ℝ)^9 := by gcongr <;> linarith
  simp only [rootResidual,Real.rpow_eq_pow] at he
  linarith only [h,he,h₁,hd,show 0 ≤ 2^(-p)*a by positivity]

lemma root_lower {a : ℝ} (ha : OptimalDepth 8 a) : 2/15 < a := by
  obtain ⟨ha,_,he⟩ := ha
  by_contra! h
  have h₁ : (13/15:ℝ)^9 ≤ (1-a)^9 := by gcongr; linarith
  simp only [rootResidual,Real.rpow_eq_pow,show (8:ℝ)+1 = 9 by norm_num,Real.rpow_ofNat,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at he
  linarith

lemma growth {p : ℝ} (hp : 8 ≤ p) :
    5/16*p ≤ (9/8:ℝ)^p := by
  have hl : 2/17 ≤ log (9/8) := by
    apply (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 9/8)).mpr
    exact (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans (by norm_num)
  let t := log (9/8)*p
  have ht : 2/17*p ≤ t := mul_le_mul_of_nonneg_right hl (by linarith)
  have h := Real.add_one_le_exp (t-1)
  rw [sub_add_cancel,Real.exp_sub,le_div_iff₀ (exp_pos _)] at h
  rw [Real.rpow_def_of_pos (by norm_num)]
  change _ ≤ exp t
  have h₁ := mul_le_mul_of_nonneg_right (show 8/3 ≤ exp 1 by linarith [Real.exp_one_gt_d9])
    (show 0 ≤ t by linarith)
  linarith

lemma square_decay {p a : ℝ} (hp : 8 ≤ p) (ha : OptimalDepth p a) (hpa : 16/15 ≤ p*a) :
    2/3*(9/7:ℝ)^(-p) ≤ 2*a*(1+a)^(-p) := by
  have ha₀ := ha.1
  have hr := mul_le_mul_of_nonneg_left (growth hp) ha₀.le
  have h₁ : 2/3 ≤ 2*a*(9/8:ℝ)^p := by linarith only [hr,hpa]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (9/7:ℝ)^(-p) by positivity)
  have he : (9/8:ℝ)^p*(9/7:ℝ)^(-p) = (8/7:ℝ)^(-p) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 9/7),← div_eq_mul_inv,
      ← Real.div_rpow (by norm_num) (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 8/7),
      ← Real.inv_rpow (by norm_num : (0:ℝ) ≤ 8/7)]
    norm_num
  rw [mul_assoc (2*a),he] at h₂
  apply h₂.trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith)
    (by linarith [root_upper hp ha]) (by linarith)) (by positivity)

lemma loss {p a : ℝ} {C : ℝ → ℝ} (ha : OptimalDepth p a)
    (hc : DifferentiableAt ℝ C p) (he : C p = 2*(1+a)^(1-p)/a)
    (hl : -deriv (fun t => log (C t)) p =
      ((1+a)*log (1+a)+(1-a)*log (1-a))/(1+a) +
      (1-a)/(1+a)*2^(-p)/(2+2^(-p))*log 2) :
    2*a*(1+a)^(-p) ≤ -deriv C p := by
  have ha₀ := ha.1
  have ha₁ : 0 < 1-a := by linarith [ha.2.1]
  have h₁ : 0 < 1+a := by positivity
  have hc₀ : 0 < C p := by rw [he]; positivity
  rw [(hc.hasDerivAt.log hc₀.ne').deriv,← neg_div] at hl
  have h : a^2/(1+a) ≤ -deriv C p/C p := by
    rw [hl]
    have h₂ := div_le_div_of_nonneg_right (entropy ha₀ (by linarith)) h₁.le
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    exact h₂.trans (le_add_of_nonneg_right (by positivity))
  have hh := (le_div_iff₀ hc₀).mp h
  rw [he,sub_eq_add_neg,Real.rpow_add h₁,Real.rpow_one] at hh
  exact le_trans (le_of_eq (by field_simp)) hh

def deep (y p : ℝ) := 2^(-p)+latitudeTerm p y

lemma deep_deriv {p y : ℝ} (hp : 8 ≤ p) (hy : 2/7 ≤ y) (hy' : y ≤ 1/2) :
    ∃ d, HasDerivAt (deep y) d p ∧ -(2/3*(9/7:ℝ)^(-p)) ≤ d := by
  have h := (hasDerivAt_id' p).neg
  have h₁ := h.const_rpow (by linarith : 0 < 1+y)
  have h₂ := h.const_rpow (by nlinarith : 0 < 2*(1-y^2))
  have h₃ := h.const_rpow (by norm_num : (0:ℝ) < 2)
  refine ⟨_,h₃.add ((h₁.const_mul 2).add h₂),?_⟩
  simp only [Pi.neg_apply]
  linarith only [deep_decay hp hy hy']

lemma comparison {p a y : ℝ} (hp : 8 ≤ p) (ha : OptimalDepth p a)
    (hy : 2/7 ≤ y) (hy' : y ≤ 1/2) :
    squareEnergy p a+1/40+44/15*(1/2-y)^2 < 6+deep y p := by
  obtain ⟨s,_,hs,hm,h⟩ := rz3
  let C := fun t => squareEnergy t (s t)
  have h₈ := h 8 (by norm_num)
  have hi : MonotoneOn (fun t => deep y t-C t) (Ici 8) := by
    apply increasing (convex_Ici _)
    intro t ht
    change 8 ≤ t at ht
    have ht₀ : 0 < t := by linarith
    obtain ⟨hz,_,_,he,_,hl⟩ := h t ht₀
    have hst := hs.differentiableAt (Ioi_mem_nhds ht₀)
    have hs₁ : 0 < 1+s t := by linarith [hz.1]
    have hs₂ : 0 < 1-(s t)^2 := by nlinarith [hz.1,hz.2.1]
    have hs₃ : 0 < 1-s t*s t := by nlinarith
    have hs₄ : 0 < 2*(1-(s t)^2) := by linarith
    have hc : DifferentiableAt ℝ C t := by
      unfold C squareEnergy planarEnergy latitudeTerm
      simp only [Real.rpow_eq_pow]
      fun_prop (disch := first | exact hs₁.ne' | exact hs₄.ne' | exact hs₃.ne')
    have hpa : 16/15 ≤ t*s t := by
      have hr : 2/15 < s 8 := root_lower h₈.1
      have hm' : 8*s 8 ≤ t*s t := hm.monotoneOn (by norm_num : (8:ℝ) ∈ Ioi 0) ht₀ ht
      linarith
    have hbound := (square_decay ht hz hpa).trans (loss hz hc he hl)
    obtain ⟨d,hd,hd'⟩ := deep_deriv ht hy hy'
    exact ⟨_,hd.sub hc.hasDerivAt,by linarith⟩
  have hdiff := hi (Set.mem_Ici.mpr (le_refl (8:ℝ))) (Set.mem_Ici.mpr hp) hp
  have hmin : C 8 ≤ squareEnergy 8 (2/15) := (h₈.2.2.2.2.1 _ (by norm_num)).1
  have he : squareEnergy p a = C p := by
    rw [(h p (by linarith)).2.1 a ha]
  rw [he]
  simp only [deep] at hdiff ⊢
  have htr := trial
  have he₈ := eighth hy hy'
  linear_combination hdiff + hmin + htr + he₈

lemma positive_margin {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 8/29) :
    0 < 1/40+44/15*v^2-4*v*u+kappa*u^2 := by
  unfold kappa
  linarith only [sq_nonneg (v-15/22*u),show u^2 ≤ (8/29:ℝ)^2 by gcongr]

/-- This whole rectangle is excluded, including the bipyramid. -/
lemma rectangle {p a x y : ℝ} (hp : 8 ≤ p) (ha : OptimalDepth p a) (hx : 0 ≤ x)
    (hy : 2/7 ≤ y) (hy' : y ≤ 1/2) (hu : p*x ≤ 8/29) :
    squareEnergy p a < planarEnergy p x y := by
  have hxy : x ≤ y := by nlinarith
  have h := comparison hp ha hy hy'
  unfold deep at h
  have hp₀ : 0 < p := by linarith
  have hu' : 0 ≤ p*x := by positivity
  linarith only [h,lower hp hx hy hxy hy' hu,positive_margin (v := 1/2-y) hu' hu]

/-! Work inside the compact two-depth triangle. This avoids any need
to lift a minimizer to a five-point configuration. -/

def triangle : Set (ℝ × ℝ) := {z | DepthDomain z.1 z.2}

def Minimal (p x y : ℝ) : Prop :=
  ∀ r s, DepthDomain r s → planarEnergy p x y ≤ planarEnergy p r s

lemma exists_min (p : ℝ) : ∃ x y, DepthDomain x y ∧ Minimal p x y := by
  have hc : IsClosed triangle := by
    have a : IsClosed {z : ℝ × ℝ | 0 ≤ z.1} := isClosed_le continuous_const continuous_fst
    have b : IsClosed {z : ℝ × ℝ | z.1 ≤ z.2} := isClosed_le continuous_fst continuous_snd
    have c : IsClosed {z : ℝ × ℝ | z.2 ≤ 1/2} := isClosed_le continuous_snd continuous_const
    exact a.inter (b.inter c)
  have hk : IsCompact triangle := by
    apply ((isCompact_Icc (a := (0:ℝ)) (b := 1/2)).prod
      (isCompact_Icc (a := (0:ℝ)) (b := 1/2))).of_isClosed_subset hc
    rintro ⟨x,y⟩ ⟨hx,hxy,hy⟩
    exact ⟨⟨hx,hxy.trans hy⟩,hx.trans hxy,hy⟩
  have hn : triangle.Nonempty := ⟨(0,0),le_rfl,le_rfl,by norm_num⟩
  have hf : ContinuousOn (fun z : ℝ × ℝ => planarEnergy p z.1 z.2) triangle := by
    rintro ⟨x,y⟩ ⟨hx,hxy,hy⟩
    change 0 ≤ x at hx
    change x ≤ y at hxy
    change y ≤ 1/2 at hy
    have hx₁ : 0 < 1+x := by linarith
    have hy₁ : 0 < 1+y := by linarith
    have hx₂ : 0 < 2*(1-x^2) := by nlinarith
    have hy₂ : 0 < 2*(1-y^2) := by nlinarith
    have hk : 0 < 1-x*y := by nlinarith
    apply ContinuousAt.continuousWithinAt
    unfold planarEnergy latitudeTerm
    simp only [Real.rpow_eq_pow]
    fun_prop (disch := left; first | exact hx₁.ne' | exact hy₁.ne' | exact hx₂.ne' | exact hy₂.ne' | exact hk.ne')
  obtain ⟨⟨x,y⟩,hd,hm⟩ := hk.exists_isMinOn hn hf
  exact ⟨x,y,hd,fun r s h => hm (a := (r,s)) h⟩

lemma boundary {p x y : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1/2)
    (hm : Minimal p x y) : (x = 0 ∧ y = 1/2) ∨ (0 < x ∧ y < 1/2) := by
  obtain ⟨dx,dy⟩ := rz10.1 p x y hp ⟨hx,hxy.le.trans hy⟩ ⟨hx.trans hxy.le,hy⟩
  rcases hx.eq_or_lt with h | h
  · subst x
    left
    have hdx : 0 ≤ 2*p*(2*y*Real.rpow (1-0*y) (-(p+1))-depthForce (p+1) 0) := by
      apply ge_of_tendsto dx.tendsto_slope_zero_right
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxy)] with t ht hu
      have ht' : 0 < t := ht
      have hu' : t < y := hu
      exact mul_nonneg (inv_nonneg.mpr ht'.le)
        (sub_nonneg.mpr (hm (0+t) y ⟨by linarith,by linarith,hy⟩))
    norm_num [depthForce] at hdx
    exact ⟨rfl,by nlinarith⟩
  rcases hy.eq_or_lt with h' | h'
  · subst y
    have hdy : 2*p*(2*x*Real.rpow (1-x*(1/2)) (-(p+1))-depthForce (p+1) (1/2)) ≤ 0 := by
      apply le_of_tendsto dy.tendsto_slope_zero_left
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (show x-1/2 < 0 by linarith))] with t ht hu
      have ht' : t < 0 := ht
      have hu' : x-1/2 < t := hu
      exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht'.le)
        (sub_nonneg.mpr (hm x (1/2+t) ⟨hx,by linarith,by linarith⟩))
    have hz : depthForce (p+1) (1/2) = 0 := by norm_num [depthForce]
    rw [hz,sub_zero,Real.rpow_eq_pow] at hdy
    have hx' : 0 < 1-x*(1/2) := by linarith
    exact False.elim (hdy.not_gt (by positivity))
  exact Or.inr ⟨h,h'⟩

lemma classify {p a x y : ℝ} (hp : 8 ≤ p) (ha : OptimalDepth p a) (hd : DepthDomain x y)
    (hm : Minimal p x y) : x = a ∧ y = a := by
  have hp₀ : 0 < p := by linarith
  obtain ⟨hx,hxy,hy⟩ := hd
  have hmin := hm a a ⟨ha.1.le,le_rfl,by linarith [ha.2.1]⟩
  rcases hxy.eq_or_lt with he | hxy
  · subst y
    obtain ⟨s,_,_,_,hs⟩ := rz3
    obtain ⟨_,hu,_,_,hm',_⟩ := hs p hp₀
    rw [hu a ha] at hmin ⊢
    obtain ⟨hl,he⟩ := hm' x ⟨hx,hy⟩
    have hx' := he.mp (le_antisymm hmin hl)
    exact ⟨hx',hx'⟩
  exfalso
  apply hmin.not_gt
  rcases boundary hp₀ hx hxy hy hm with ⟨rfl,rfl⟩ | ⟨hx',hy'⟩
  · exact rectangle hp ha le_rfl (by norm_num) le_rfl (by norm_num)
  have h₁ : IsLocalMin (fun t => planarEnergy p t y) x := by
    filter_upwards [Ioo_mem_nhds hx' hxy] with t ht
    exact hm t y ⟨ht.1.le,ht.2.le,hy⟩
  have h₂ : IsLocalMin (fun t => planarEnergy p x t) y := by
    filter_upwards [Ioo_mem_nhds hxy hy'] with t ht
    exact hm x t ⟨hx,ht.1.le,ht.2.le⟩
  obtain ⟨hz,hb⟩ := rz15 p x y hp hx' hxy hy' h₁.deriv_eq_zero h₂.deriv_eq_zero
  have hd : 0 < 1+y := by linarith
  have hu := shallow hp hz ((div_lt_one hd).mpr (by linarith)) hx' hb
  have hv := (lt_div_iff₀ hd).mp hz
  exact rectangle hp ha hx (by linarith) hy hu.le

end Large
open Large

/-- RZ-7. On the closed triangle every minimum is the optimal diagonal point. -/
theorem rz7 : LargeExponents := by
  intro p a x y hp ha hd
  obtain ⟨r,s,hr,hm⟩ := exists_min p
  obtain ⟨rfl,rfl⟩ := classify hp ha hr hm
  refine ⟨hm x y hd,?_,?_⟩
  · intro he
    exact classify hp ha hd (fun b c h => he.trans_le (hm b c h))
  · rintro ⟨rfl,rfl⟩
    rfl

end
end FivePointMonotone.Solutions.Riesz
