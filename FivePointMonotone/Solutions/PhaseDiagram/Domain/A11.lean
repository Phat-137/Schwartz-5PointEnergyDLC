import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain
open FivePointMonotone FivePointMonotone.PhaseDiagram.Domain Set Filter
open scoped Topology

noncomputable section
namespace A11

/-- The data of the decreasing half of the fixed-product minimizer curve (R12). -/
structure Branch (v : ℝ) where
  pos : 0 < v
  c : ℝ
  hc : c ∈ Ioo 0 (1/2)
  peak : ∀ x ∈ Ioo 0 (1/2), k v x = 0 ↔ x = c
  inc : StrictMonoOn (h v) (Ioo 0 c)
  dec : StrictAntiOn (h v) (Ioo c (1/2))
  zero : uniqueMinOn (gaussian v) (fiber 0) endpoint
  a : ℝ → ℝ
  cont : ContinuousOn a (Ioo c (1/2))
  anti : StrictAntiOn a (Ioo c (1/2))
  prodAnti : StrictAntiOn (fun b => a b*b) (Ioo c (1/2))
  tip : Tendsto a (𝓝[<] (1/2)) (𝓝 0)
  start : Tendsto (fun b => a b*b) (𝓝[>] c) (𝓝 (c^2))
  info : ∀ b ∈ Ioo c (1/2), 0 < a b ∧ a b < c ∧ h v (a b) = h v b ∧
    uniqueMinOn (gaussian v) (fiber (a b*b)) (a b,b) ∧
    0 < deriv (h v) (a b) ∧ deriv (h v) b < 0 ∧
    0 < deriv (deriv (productEnergy v (a b*b))) b
  cover : ∀ u ∈ Ioo 0 (c^2), ∃ b ∈ Ioo c (1/2), a b*b = u

lemma branch {v : ℝ} (shape : GaussianShape) (hv : 0 < v) : Nonempty (Branch v) := by
  obtain ⟨c, hc, _, inc, dec, peak, zero, _, a, cont, anti, prodAnti, tip, start, info,
    cover⟩ := shape v hv
  exact ⟨⟨hv, c, hc, peak, inc, dec, zero, a, cont, anti, prodAnti, tip, start, info, cover⟩⟩

lemma kernel_eq {v a b : ℝ} (hab : a < b) :
    kernel v (a,b) = (h v a - h v b) / (b-a) := by
  simp [kernel, hab.ne]

lemma kernel_zero {v a b : ℝ} (hab : a < b) :
    kernel v (a,b) = 0 ↔ h v a = h v b := by
  rw [kernel_eq hab, div_eq_zero_iff, or_iff_left (sub_pos.mpr hab).ne', sub_eq_zero]

lemma h_cont (v : ℝ) : Continuous (h v) := by
  unfold h gaussian
  fun_prop

lemma energy_cont (v : ℝ) : Continuous (energyAt v) := by
  unfold energyAt familyEnergy Foundation.depthEnergy gaussian
  fun_prop

namespace Branch
variable {v : ℝ} (B : Branch v) {a b : ℝ}

lemma left (ha : 0 < a) (hab : a < b) (hb : b ≤ B.c) : h v a < h v b := by
  obtain ⟨d, had, hdb⟩ := exists_between hab
  have hd : d ∈ Ioo 0 B.c := ⟨ha.trans had, hdb.trans_le hb⟩
  apply (B.inc ⟨ha, hab.trans_le hb⟩ hd had).trans_le
  refine ge_of_tendsto ((h_cont v).continuousAt.continuousWithinAt
    (s := Iio b) (x := b)) ?_
  filter_upwards [Ioo_mem_nhdsLT hdb] with x hx
  exact (B.inc hd ⟨hd.1.trans hx.1, hx.2.trans_le hb⟩ hx.1).le

lemma right (ha : B.c ≤ a) (hab : a < b) (hb : b < 1/2) : h v b < h v a := by
  obtain ⟨d, had, hdb⟩ := exists_between hab
  have hd : d ∈ Ioo B.c (1/2) := ⟨ha.trans_lt had, hdb.trans hb⟩
  apply (B.dec hd ⟨ha.trans_lt hab, hb⟩ hdb).trans_le
  refine ge_of_tendsto ((h_cont v).continuousAt.continuousWithinAt
    (s := Ioi a) (x := a)) ?_
  filter_upwards [Ioo_mem_nhdsGT had] with x hx
  exact (B.dec ⟨ha.trans_lt hx.1, hx.2.trans hd.2⟩ hd hx.2).le

lemma classify (ha : 0 < a) (hab : a < b) (hb : b < 1/2)
    (hk : kernel v (a,b) = 0) : b ∈ Ioo B.c (1/2) ∧ a = B.a b := by
  have eq := (kernel_zero hab).mp hk
  have hcb : B.c < b := lt_of_not_ge fun h => (B.left ha hab h).ne eq
  have hac : a < B.c := lt_of_not_ge fun h => (B.right h hab hb).ne eq.symm
  have hi := B.info b ⟨hcb, hb⟩
  exact ⟨⟨hcb, hb⟩, B.inc.injOn ⟨ha, hac⟩ ⟨hi.1, hi.2.1⟩ (eq.trans hi.2.2.1.symm)⟩

lemma between (hb : b ∈ Ioo B.c (1/2)) (haa : B.a b ≤ a) (hab : a < b) :
    h v b ≤ h v a := by
  rcases le_or_gt B.c a with hca | hac
  · exact (B.right hca hab hb.2).le
  have hi := B.info b hb
  rw [← hi.2.2.1]
  exact B.inc.monotoneOn ⟨hi.1, hi.2.1⟩ ⟨hi.1.trans_le haa, hac⟩ haa

lemma lower (ha : 0 < a) (hab : a < b) (hb : b < 1/2) (hgt : h v b < h v a) :
    b ∈ Ioo B.c (1/2) ∧ B.a b < a := by
  have hcb : B.c < b := lt_of_not_ge fun h => (B.left ha hab h).asymm hgt
  have hi := B.info b ⟨hcb,hb⟩
  refine ⟨⟨hcb,hb⟩, lt_of_not_ge fun hle => hgt.not_ge ?_⟩
  rw [← hi.2.2.1]
  exact B.inc.monotoneOn ⟨ha, hle.trans_lt hi.2.1⟩ ⟨hi.1,hi.2.1⟩ hle

lemma ker (hb : b ∈ Ioo B.c (1/2)) : kernel v (B.a b,b) = 0 := by
  have hi := B.info b hb
  exact (kernel_zero (hi.2.1.trans hb.1)).mpr hi.2.2.1

lemma prod_le (hb : b ∈ Ioo B.c (1/2)) : B.a b * b ≤ B.c^2 := by
  refine ge_of_tendsto B.start ?_
  filter_upwards [Ioo_mem_nhdsGT hb.1] with x hx
  exact (B.prodAnti ⟨hx.1, hx.2.trans hb.2⟩ hb hx.2).le

lemma represent (hb : b ∈ Ioo B.c (1/2)) {u : ℝ} (hu : 0 < u)
    (hub : u < B.a b*b) : ∃ d ∈ Ioo B.c (1/2), b < d ∧ B.a d*d = u := by
  obtain ⟨d, hd, he⟩ := B.cover u ⟨hu, hub.trans_le (B.prod_le hb)⟩
  exact ⟨d, hd, (B.prodAnti.lt_iff_gt hd hb).mp (he.trans_lt hub), he⟩

end Branch

/-- We use only the signs of the soft kernels, the ordering of the boundary
indices, and the exterior part of the separation theorem. -/
structure Data where
  s : ℝ
  m : ℝ
  A : ℝ → ℝ
  L : ℝ → ℝ
  S : Param → ℝ
  hs : s ∈ Ioo 0 (3/20)
  hm : 69/10 < m
  ks : k m s = 0
  cont : ContinuousOn L (Ico s (1/2))
  mono : StrictMonoOn L (Ico s (1/2))
  base : L s = m
  pts : ∀ b ∈ Ioo s (1/2), boundaryCandidate s (A b,b) ∧ boundaryRoot (A b,b) (L b)
  sep : CurveSeparation s A L
  shape : GaussianShape
  soft : ∀ p ∈ softIndexDomain, 0 < S p ∧ kernel (S p) p = 0 ∧
    0 < deriv (fun l => kernel l p) (S p) ∧
    (∀ x > 0, (kernel x p = 0 ↔ x = S p) ∧ (kernel x p < 0 ↔ x < S p)) ∧
    uniqueMinOn (gaussian (S p)) (fiber (z p)) p
  anti : ∀ b, StrictAntiOn (fun a => S (a,b)) {a | (a,b) ∈ softIndexDomain}

namespace Data
variable (D : Data) {v a b : ℝ}

lemma half : D.s < 1/2 := D.hs.2.trans (by norm_num)
lemma pos : 0 < D.m := lt_trans (by norm_num) D.hm

lemma inc (hb : b ∈ Ioo D.s (1/2)) : D.m < D.L b := by
  rw [← D.base]
  exact D.mono ⟨le_rfl, D.half⟩ ⟨hb.1.le,hb.2⟩ hb.1

lemma onCurve (hb : b ∈ Ioo D.s (1/2)) :
    (D.A b,b) ∈ softIndexDomain ∧ D.L b = D.S (D.A b,b) := by
  obtain ⟨⟨ha, hab, hs, _⟩, hl, hk, _⟩ := D.pts b hb
  have hd : (D.A b,b) ∈ softIndexDomain := ⟨ha, hab, hs⟩
  exact ⟨hd, ((D.soft _ hd).2.2.2.1 _ hl).1.mp hk⟩

lemma curve_lt (B : Branch v) (hb : b ∈ Ioo D.s (1/2)) (hv : v < D.L b)
    (hbc : b ∈ Ioo B.c (1/2)) : D.A b < B.a b := by
  obtain ⟨hd, he⟩ := D.onCurve hb
  have hk := ((D.soft _ hd).2.2.2.1 _ B.pos).2.mpr (hv.trans_eq he)
  have hab : D.A b < b := hd.2.1
  rw [kernel_eq hab, div_lt_iff₀ (sub_pos.mpr hab), zero_mul, sub_neg] at hk
  exact lt_of_not_ge fun ha => hk.not_ge (B.between hbc ha hab)

lemma curve_gt (B : Branch v) (hb : b ∈ Ioo D.s (1/2)) (hv : D.L b < v) :
    b ∈ Ioo B.c (1/2) ∧ B.a b < D.A b := by
  obtain ⟨hd, he⟩ := D.onCurve hb
  have hh := (D.soft _ hd).2.2.2.1 _ B.pos
  have hlt : D.S (D.A b,b) < v := he.symm.trans_lt hv
  have hk : 0 < kernel v (D.A b,b) :=
    lt_of_le_of_ne (not_lt.mp (mt hh.2.mp hlt.not_gt)) (Ne.symm (mt hh.1.mp hlt.ne'))
  have hab : D.A b < b := hd.2.1
  rw [kernel_eq hab, div_pos_iff_of_pos_right (sub_pos.mpr hab), sub_pos] at hk
  exact B.lower hd.1 hab hb.2 hk

lemma interior (hp : (a,b) ∈ interiorBand D.s D.A) :
    (a,b) ∈ softIndexDomain ∧ b < 1/2 ∧ D.m < D.S (a,b) ∧
      (D.s < b → D.L b < D.S (a,b)) := by
  change 0 < a ∧ a < b ∧ (b ≤ D.s ∨ (D.s < b ∧ b < 1/2 ∧ a < D.A b)) at hp
  obtain ⟨ha, hab, hb | ⟨hsb, hb, haA⟩⟩ := hp
  · have hd : (a,b) ∈ softIndexDomain := ⟨ha, hab, by dsimp; linarith [D.hs.2]⟩
    obtain ⟨B⟩ := branch D.shape D.pos
    have hc : D.s = B.c := (B.peak _ ⟨D.hs.1, D.half⟩).mp D.ks
    have hk : kernel D.m (a,b) < 0 := by
      rw [kernel_eq hab]
      exact div_neg_of_neg_of_pos (sub_neg.mpr (B.left ha hab (hb.trans_eq hc))) (sub_pos.mpr hab)
    exact ⟨hd, hb.trans_lt D.half, ((D.soft _ hd).2.2.2.1 _ D.pos).2.mp hk,
      fun h => False.elim (hb.not_gt h)⟩
  · obtain ⟨hdA, he⟩ := D.onCurve ⟨hsb,hb⟩
    have hsum : D.A b + b < 1/2 := hdA.2.2
    have hd : (a,b) ∈ softIndexDomain := ⟨ha, hab, by dsimp; linarith⟩
    have hl : D.L b < D.S (a,b) := he.trans_lt (D.anti b hd hdA haA)
    exact ⟨hd, hb, (D.inc ⟨hsb,hb⟩).trans hl, fun _ => hl⟩

lemma beyond (B : Branch v) {x : ℝ} (hb : b ∈ Ioo B.c (1/2))
    (hx : x ∈ Ioo B.c (1/2)) (hbx : b < x) (ha : B.a b < D.s)
    (hz : B.a b*b < 33/1000) (hsx : D.s < x) (hv : v < D.L x) :
    0 < gap v (B.a x,x) := by
  have hi := B.info x hx
  have he : exteriorCandidate D.s (B.a x,x) := ⟨hi.1, hi.2.1.trans hx.1, hx.2,
    (B.anti hb hx hbx).trans ha, (B.prodAnti hb hx hbx).trans hz⟩
  obtain ⟨β,hβ⟩ := (D.sep x ⟨hsx,hx.2⟩).2 _ (D.curve_lt B ⟨hsx,hx.2⟩ hv hx) he
  simpa only [B.ker hx, mul_zero, add_zero] using hβ v B.pos

end Data

def D₀ (a : ℝ) : ℝ := 1 - a - 2*a^2
def q (v a : ℝ) : ℝ := 2*a * Real.exp (-(v*D₀ a))

/-- This is the numerator of the radial ratio in (14). -/
def score (v a b : ℝ) : ℝ := Real.exp (-(v*a)*(1+b)) * (1 - q v a)

def body (v a : ℝ) : ℝ := 2 * gaussian v (-a) + gaussian v (2*a^2-1)
def drive (v a : ℝ) : ℝ := gaussian v (-a) - 2*a*gaussian v (2*a^2-1)

lemma score_eq (v a b : ℝ) : gaussian v (a*b) * score v a b = drive v a := by
  unfold gaussian score q drive D₀
  unfold gaussian
  rw [← mul_assoc, ← Real.exp_add, mul_sub, mul_one,
    mul_left_comm _ (2*a), ← Real.exp_add]
  ring_nf

lemma h_eq (v a : ℝ) : h v a = a * drive v a := by
  unfold h drive
  ring

lemma h_scaled (v a : ℝ) :
    v * h v a = (v*a) * Real.exp (-(v*a)) * (1 - q v a) := by
  rw [h_eq, ← score_eq v a 0]
  simp only [mul_zero, gaussian, Real.exp_zero, one_mul, score, add_zero, mul_one]
  ring

lemma body_deriv (v a : ℝ) : HasDerivAt (body v) (-2*v*drive v a) a := by
  have hh := hasDerivAt_id' a
  have he := (hh.fun_neg.const_mul v).exp.const_mul 2
  have hf := ((((hh.fun_pow 2).const_mul 2).sub_const 1).const_mul v).exp
  refine (he.fun_add hf).congr_deriv ?_
  unfold drive gaussian
  ring

lemma h_deriv (v a : ℝ) : HasDerivAt (h v) (-k v a) a := by
  have hh := hasDerivAt_id' a
  have he := hh.fun_mul (hh.fun_neg.const_mul v).exp
  have hf := ((hh.fun_pow 2).const_mul 2).fun_mul
    ((((hh.fun_pow 2).const_mul 2).sub_const 1).const_mul v).exp
  refine (he.fun_sub hf).congr_deriv ?_
  unfold k gaussian
  ring

lemma product_eq (v u b : ℝ) (hb : b ≠ 0) :
    productEnergy v u b = body v (u/b) + body v b + 4 * gaussian v u := by
  unfold productEnergy energyAt familyEnergy Foundation.depthEnergy body
  dsimp
  rw [div_mul_cancel₀ _ hb]
  ring

lemma radial_deriv {b : ℝ} (v a : ℝ) (hb : 0 < b) :
    HasDerivAt (fun u => productEnergy v u b)
      ((2*v/b * gaussian v (a*b)) * (2*b - score v a b)) (a*b) := by
  have h₁ := (body_deriv v (a*b/b)).comp (h := fun u => u/b) (a*b) ((hasDerivAt_id' (a*b)).div_const b)
  have h₂ := (((hasDerivAt_id' (a*b)).const_mul v).exp).const_mul 4
  have he : (fun u => productEnergy v u b) =
      (fun u => body v (u/b) + body v b + 4 * gaussian v u) :=
    funext fun u => product_eq v u b hb.ne'
  rw [he]
  refine ((h₁.add_const (body v b)).fun_add h₂).congr_deriv ?_
  rw [mul_div_cancel_right₀ _ hb.ne', ← score_eq v a b]
  unfold gaussian
  field_simp
  ring

lemma tangent_deriv {a b : ℝ} (v : ℝ) (hb : 0 < b) (hab : a < b) :
    deriv (productEnergy v (a*b)) b = (2*v*(b-a)/b) * kernel v (a,b) := by
  have h₁ := (body_deriv v (a*b/b)).comp (h := fun t => a*b/t) b
    ((hasDerivAt_const b (a*b)).fun_div (hasDerivAt_id' b) hb.ne')
  have he : productEnergy v (a*b) =ᶠ[𝓝 b]
      (fun t => body v (a*b/t) + body v t + 4 * gaussian v (a*b)) := by
    filter_upwards [eventually_gt_nhds hb] with t ht
    exact product_eq _ _ _ ht.ne'
  rw [he.deriv_eq]
  have h₂ : HasDerivAt (fun t => body v (a*b/t) + body v t + 4 * gaussian v (a*b))
      (-2*v*drive v (a*b/b)*((0*b-a*b*1)/b^2) + -2*v*drive v b + 0) b :=
    ((h₁.fun_add (body_deriv v b)).fun_add (hasDerivAt_const b _))
  rw [h₂.deriv, mul_div_cancel_right₀ _ hb.ne', kernel_eq hab, h_eq, h_eq]
  have hba := sub_pos.mpr hab
  field_simp
  ring

lemma tangent_pos {v a b : ℝ} (hv : 0 < v) (hb : 0 < b) (hab : a < b)
    (hk : kernel v (a,b) = 0) (hd : 0 < deriv (fun x => kernel x (a,b)) v) :
    0 < deriv (fun x => deriv (productEnergy x (a*b)) b) v := by
  have hf : DifferentiableAt ℝ (fun x => kernel x (a,b)) v :=
    differentiableAt_of_deriv_ne_zero hd.ne'
  have he : (fun x => deriv (productEnergy x (a*b)) b) =
      (fun x => (2*x*(b-a)/b) * kernel x (a,b)) :=
    funext fun x => tangent_deriv x hb hab
  have hg := ((((hasDerivAt_id' v).const_mul 2).mul_const (b-a)).div_const b)
  rw [he, (hg.fun_mul hf.hasDerivAt).deriv, hk, mul_zero, zero_add]
  exact mul_pos (div_pos (mul_pos (by positivity) (sub_pos.mpr hab)) hb) hd

lemma exp_three : 10 < Real.exp 3 := by
  have hl : (5/2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp := pow_lt_pow_left₀ hl (by norm_num) (by decide : (3 : ℕ) ≠ 0)
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp
  linarith

lemma exp_five : 70 < Real.exp 5 := by
  have hl : (5/2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp := pow_lt_pow_left₀ hl (by norm_num) (by decide : (5 : ℕ) ≠ 0)
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp
  linarith

lemma exp_linear {t r C : ℝ} (ht : r ≤ t) (hr : C < Real.exp r) :
    C * (t-r+1) < Real.exp t := by
  calc
    _ < Real.exp r * (t-r+1) := mul_lt_mul_of_pos_right hr (by linarith)
    _ ≤ Real.exp r * Real.exp (t-r) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_sub_cancel]

lemma D_pos {a : ℝ} (ha : 0 < a) (ha' : a < 1/2) : 0 < D₀ a := by
  unfold D₀
  nlinarith [mul_pos (sub_pos.mpr ha') (show 0 < 1+a by linarith)]

lemma q_lt {v a : ℝ} (hv : 0 < v) (ha : 0 < a) (ha' : a < 1/2) : q v a < 1 := by
  have h : Real.exp (-(v*D₀ a)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos
    (mul_pos hv (D_pos ha ha')))
  exact (mul_lt_of_lt_one_right (by positivity : 0 < 2*a) h).trans (by linarith)

lemma q_anti {v w a d : ℝ} (hv : 0 < v) (hvw : v < w) (hd : 0 < d)
    (hda : d < a) (ha : a < 1/2) : q w d < q v a := by
  have hD : D₀ a < D₀ d := by
    unfold D₀
    nlinarith [sq_lt_sq' (by linarith : -a < d) hda]
  have h₁ : v*D₀ a < w*D₀ d := mul_lt_mul hvw hD.le (D_pos (hd.trans hda) ha) (hv.trans hvw).le
  exact mul_lt_mul (by linarith : 2*d < 2*a)
    (Real.exp_le_exp.mpr (neg_le_neg h₁.le)) (Real.exp_pos _) (by linarith)

lemma small_score {v a b : ℝ} (hv : 69/10 < v) (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 3/20) (hva : v*a < 1) : 2*b < score v a b := by
  have hD : 4/5 ≤ D₀ a := by
    unfold D₀
    nlinarith [sq_le_sq' (by linarith : -(3/20) ≤ a) (by linarith : a ≤ 3/20)]
  have ht : 5 < v*D₀ a := by nlinarith
  have hq : q v a < 1/100 := by
    unfold q
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith [exp_five.trans (Real.exp_lt_exp.mpr ht)]
  have he : Real.exp (v*a*(1+b)) ≤ 16/5 := by
    have ht' : v*a*(1+b) ≤ 1+3/20 := by nlinarith
    refine (Real.exp_le_exp.mpr ht').trans ?_
    rw [Real.exp_add]
    have he₁ : Real.exp 1 < 68/25 := by linarith [Real.exp_one_lt_d9]
    have he₂ := Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0:ℝ) ≤ 3/20) (by norm_num : (3:ℝ)/20 < 1)
    nlinarith [mul_le_mul he₁.le he₂ (Real.exp_pos _).le (by norm_num)]
  unfold score
  rw [neg_mul, Real.exp_neg, inv_mul_eq_div, lt_div_iff₀ (Real.exp_pos _)]
  nlinarith [mul_le_mul (show 2*b ≤ 3/10 by linarith) he (Real.exp_pos _).le (by norm_num)]

lemma scaled_lt_one {v : ℝ} (B : Branch v) {b : ℝ} (hb : b ∈ Ioo B.c (1/2)) :
    v*B.a b < 1 := by
  have hi := B.info b hb
  have hd := hi.2.2.2.2.1
  rw [(h_deriv v _).deriv, neg_pos] at hd
  by_contra! hge
  have ha := hi.1
  have hv := B.pos
  unfold k gaussian at hd
  have hu : 0 ≤ v * B.a b - 1 := sub_nonneg.mpr hge
  exact hd.not_ge (by positivity)

/-- Beyond b = 3/20 the derivative of v h_v(b) is already negative.
The three ranges need only supporting lines of the exponential at 0, 3, 5. -/
lemma scaled_sign {v b : ℝ} (hv : 69/10 ≤ v) (hb : 3/20 ≤ b) (hb' : b < 1/2) :
    2*b*(v*D₀ b) < (v*b-1) * (Real.exp (v*D₀ b) - 2*b) := by
  let t := v*D₀ b
  have ht : 0 < t := mul_pos (by linarith) (D_pos (by linarith) hb')
  have hu : 0 < v*b - 1 := by nlinarith
  change 2*b*t < (v*b-1)*(Real.exp t - 2*b)
  suffices h : ∃ C : ℝ, 2*b < (v*b-1)*C ∧ C*t ≤ Real.exp t - 2*b by
    obtain ⟨C,h₁,h₂⟩ := h
    calc
      _ < (v*b-1)*C*t := mul_lt_mul_of_pos_right h₁ ht
      _ = _ := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hu.le
  by_cases h₃ : 3/10 ≤ b
  · exact ⟨1, by nlinarith, by linarith [Real.add_one_le_exp t]⟩
  by_cases h₂ : 9/50 ≤ b
  · have hD : 1/2 ≤ D₀ b := by
      unfold D₀
      nlinarith [sq_le_sq' (by linarith : -(3/10) ≤ b) (by linarith : b ≤ 3/10)]
    have ht' : 3 ≤ t := by unfold t; nlinarith
    exact ⟨3, by nlinarith, by linarith [exp_linear ht' exp_three]⟩
  have hD : 3/4 ≤ D₀ b := by
    unfold D₀
    nlinarith [sq_le_sq' (by linarith : -(9/50) ≤ b) (by linarith : b ≤ 9/50)]
  have ht' : 5 ≤ t := by unfold t; nlinarith
  exact ⟨12, by nlinarith, by linarith [exp_linear ht' exp_five]⟩

lemma scaled_deriv (v b : ℝ) :
    HasDerivAt (fun w => w*h w b)
      (b * gaussian v (2*b^2-1) *
        (2*b*(v*D₀ b) - (v*b-1)*(Real.exp (v*D₀ b) - 2*b))) v := by
  have hi := hasDerivAt_id' v
  have h₁ := ((hi.mul_const (-b)).exp).const_mul b
  have h₂ := ((hi.mul_const (2*b^2-1)).exp).const_mul (2*b^2)
  refine (hi.fun_mul (h₁.fun_sub h₂)).congr_deriv ?_
  have he : Real.exp (v*(-b)) = Real.exp (v*(2*b^2-1)) * Real.exp (v*D₀ b) := by
    rw [← Real.exp_add]
    congr 1
    unfold D₀
    ring
  unfold gaussian
  rw [he]
  unfold D₀
  ring

lemma scaled_anti {b : ℝ} (hb : 3/20 ≤ b) (hb' : b < 1/2) :
    StrictAntiOn (fun v => v*h v b) (Ici (69/10)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · unfold h gaussian
    fun_prop
  intro v hv
  rw [(scaled_deriv v b).deriv]
  have hp : 0 < b := by linarith
  exact mul_neg_of_pos_of_neg (mul_pos hp (Real.exp_pos _))
    (sub_neg.mpr (scaled_sign (interior_subset hv) hb hb'))

/-- Compare at a fixed scaled shallow depth. This replaces implicit
differentiation of the soft-index branch. -/
lemma scaled_compare {v w b a : ℝ} (B : Branch w) (hv : 69/10 < v) (hvw : v < w)
    (hb : b ∈ Ioo B.c (1/2)) (hb' : 3/20 ≤ b) (ha : 0 < a) (hab : a < b)
    (he : h v a = h v b) : w * B.a b < v * a := by
  have hv₀ : 0 < v := by linarith
  have hw := B.pos
  let x := v*a/w
  have hx : 0 < x := div_pos (mul_pos hv₀ ha) hw
  have hxa : x < a := (div_lt_iff₀ hw).mpr (by nlinarith)
  have hwx : w*x = v*a := mul_div_cancel₀ _ hw.ne'
  have hx' : v*h v a < w*h w x := by
    rw [h_scaled, h_scaled, hwx]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left (q_anti hv₀ hvw hx hxa
      (hab.trans hb.2)) 1) (by positivity)
  have hgt : h w b < h w x := by
    apply lt_of_mul_lt_mul_left _ hw.le
    rw [he] at hx'
    exact ((scaled_anti hb' hb.2) hv.le (hv.trans hvw).le hvw).trans hx'
  have hlt := (B.lower hx (hxa.trans hab) hb.2 hgt).2
  exact (mul_lt_mul_of_pos_left hlt hw).trans_eq hwx

lemma score_inc {v w b a : ℝ} (B : Branch w) (hv : 69/10 < v) (hvw : v < w)
    (hb : b ∈ Ioo B.c (1/2)) (hb' : 3/20 ≤ b) (ha : 0 < a) (hab : a < b)
    (he : h v a = h v b) : score v a b < score w (B.a b) b := by
  have hs := scaled_compare B hv hvw hb hb' ha hab he
  have hpos := (B.info b hb).1
  have hv₀ : 0 < v := by linarith
  have hlt : B.a b < a := lt_of_mul_lt_mul_left
    ((mul_lt_mul_of_pos_right hvw hpos).trans hs) hv₀.le
  exact mul_lt_mul (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_right (neg_lt_neg hs) (by linarith : 0 < 1+b)))
    (sub_lt_sub_left (q_anti hv₀ hvw hpos hlt (hab.trans hb.2)) 1).le
    (sub_pos.mpr (q_lt hv₀ ha (hab.trans hb.2))) (Real.exp_pos _).le

lemma original {b : ℝ} (v a : ℝ) (hb : 0 < b) :
    productEnergy v (a*b) b = energyAt v (a,b) := by
  unfold productEnergy
  rw [mul_div_cancel_right₀ _ hb.ne']

lemma trial {b u : ℝ} (hb : 0 < b) (hb' : b < 1/2) (hu : 0 < u) (hub : u < b*b) :
    (u/b,b) ∈ fiber u :=
  ⟨⟨(div_pos hu hb).le, ((div_lt_iff₀ hb).mpr hub).le, hb'.le⟩, div_mul_cancel₀ u hb.ne'⟩

namespace Branch
variable {v : ℝ} (B : Branch v) {a b d u : ℝ}

def val (b : ℝ) := energyAt v (B.a b,b)

lemma bpos (hb : b ∈ Ioo B.c (1/2)) : 0 < b := B.hc.1.trans hb.1
lemma lt (hb : b ∈ Ioo B.c (1/2)) : B.a b < b := (B.info b hb).2.1.trans hb.1
lemma prod_pos (hb : b ∈ Ioo B.c (1/2)) : 0 < B.a b*b :=
  mul_pos (B.info b hb).1 (B.bpos hb)
lemma prod_lt (hb : b ∈ Ioo B.c (1/2)) : B.a b*b < b*b :=
  mul_lt_mul_of_pos_right (B.lt hb) (B.bpos hb)

lemma minimal (hb : b ∈ Ioo B.c (1/2)) : isMinOn (gaussian v) (fiber (B.a b*b)) (B.a b,b) :=
  ((B.info b hb).2.2.2.1 _).mpr rfl

lemma compare (hd : d ∈ Ioo B.c (1/2)) (he : B.a d*d = u)
    {p : Param} (hp : p ∈ fiber u) : B.val d ≤ energyAt v p := by
  subst u
  exact (B.minimal hd).2 p hp

lemma contVal : ContinuousOn B.val (Ioo B.c (1/2)) :=
  (energy_cont v).comp_continuousOn (B.cont.prodMk continuousOn_id)

lemma tipVal : Tendsto B.val (𝓝[<] (1/2)) (𝓝 (energyAt v endpoint)) := by
  have h₁ : Tendsto (fun b : ℝ => (B.a b,b)) (𝓝[<] (1/2)) (𝓝 endpoint) :=
    B.tip.prodMk_nhds (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  exact (energy_cont v).continuousAt.tendsto.comp h₁

/-- Move radially at fixed b, then use the minimizing point on the new
fiber. No differentiability of the minimizing branch is needed. -/
lemma descend (hd : d ∈ Ioo B.c (1/2)) (hb : b ∈ Ioo B.c (1/2)) (hdb : d < b)
    (hr : deriv (fun u => productEnergy v u b) (B.a b*b) < 0) :
    ∃ x ∈ Ioo d b, B.val x < B.val b := by
  have hder := radial_deriv v (B.a b) (B.bpos hb)
  have hs := hder.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)
  rw [hder.deriv] at hr
  have hbound : B.a b*b < min (B.a d*d) (b*b) :=
    lt_min (B.prodAnti hd hb hdb) (B.prod_lt hb)
  obtain ⟨u, hu, hsl⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hbound)).and
    (hs.eventually_lt_const hr)).exists
  have hpos := (B.prod_pos hb).trans hu.1
  obtain ⟨x, hx, hdx, he⟩ := B.represent hd hpos (lt_min_iff.mp hu.2).1
  have hxb : x < b := (B.prodAnti.lt_iff_gt hb hx).mp (hu.1.trans_eq he.symm)
  refine ⟨x, ⟨hdx,hxb⟩, (B.compare hx he
    (trial (B.bpos hb) hb.2 hpos (lt_min_iff.mp hu.2).2)).trans_lt ?_⟩
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hu.1), zero_mul, sub_neg,
    original v _ (B.bpos hb)] at hsl
  exact hsl

end Branch

namespace Data
variable (D : Data) {v b d : ℝ}

lemma curve_branch (B : Branch v) (hb : b ∈ Ioo D.s (1/2)) (hL : D.L b = v) :
    b ∈ Ioo B.c (1/2) ∧ D.A b = B.a b ∧ B.val b = energyAt v endpoint := by
  obtain ⟨⟨ha,hab,_⟩, _, hk, hg⟩ := D.pts b hb
  rw [hL] at hk hg
  obtain ⟨hc,he⟩ := B.classify ha hab hb.2 hk
  change D.A b = B.a b at he
  rw [he] at hg
  exact ⟨hc, he, sub_eq_zero.mp hg⟩

/-- At an equal-energy boundary point all smaller positive products have
larger energy by exterior separation. Restrict the left slope to the ray
with second coordinate fixed. -/
lemma curve_score (hb : b ∈ Ioo D.s (1/2)) : 2*b ≤ score (D.L b) (D.A b) b := by
  obtain ⟨hcan, hroot⟩ := D.pts b hb
  obtain ⟨B⟩ := branch D.shape hroot.1
  obtain ⟨hc, he, hval⟩ := D.curve_branch B hb rfl
  rw [he] at hcan ⊢
  have hd := radial_deriv (D.L b) (B.a b) (B.bpos hc)
  have hp : 0 < 2*D.L b/b * gaussian (D.L b) (B.a b*b) :=
    mul_pos (div_pos (mul_pos (by norm_num) B.pos) (B.bpos hc)) (Real.exp_pos _)
  apply sub_nonpos.mp
  refine nonpos_of_mul_nonpos_right ?_ hp
  refine le_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)) ?_
  filter_upwards [Ioo_mem_nhdsLT (B.prod_pos hc)] with u hu
  obtain ⟨x,hx,hbx,hex⟩ := B.represent hc hu.1 hu.2
  have hL := D.mono ⟨hb.1.le,hb.2⟩ ⟨(hb.1.trans hbx).le,hx.2⟩ hbx
  have hg := D.beyond B hc hx hbx hcan.2.2.2.1 hcan.2.2.2.2 (hb.1.trans hbx) hL
  have ht := B.compare hx hex (trial (B.bpos hc) hb.2 hu.1 (hu.2.trans (B.prod_lt hc)))
  rw [slope_def_field, original _ _ (B.bpos hc)]
  apply div_nonpos_of_nonneg_of_nonpos _ (sub_nonpos.mpr hu.2.le)
  apply sub_nonneg.mpr
  exact hval.le.trans ((sub_pos.mp hg).le.trans ht)

/-- Characterization of the strictly descending portion in the product
coordinate, with the second coordinate ordered in the reverse direction. -/
def inside (v b : ℝ) := D.s < b → D.L b < v

lemma score_gt (B : Branch v) (hv : D.m < v) (hb : b ∈ Ioo B.c (1/2))
    (hi : D.inside v b) : 2*b < score v (B.a b) b := by
  rcases le_or_gt b (3/20) with hsmall | hlarge
  · exact small_score (D.hm.trans hv) (B.info b hb).1 (B.lt hb) hsmall (scaled_lt_one B hb)
  have hs := D.hs.2.trans hlarge
  have hd : b ∈ Ioo D.s (1/2) := ⟨hs,hb.2⟩
  obtain ⟨⟨ha,hab,_⟩, _, hk, _⟩ := D.pts b hd
  exact (D.curve_score hd).trans_lt (score_inc B (D.hm.trans (D.inc hd)) (hi hs) hb
    hlarge.le ha hab ((kernel_zero hab).mp hk))

lemma radial_neg (B : Branch v) (hv : D.m < v) (hb : b ∈ Ioo B.c (1/2))
    (hi : D.inside v b) :
    deriv (fun u => productEnergy v u b) (B.a b*b) < 0 := by
  rw [(radial_deriv _ _ (B.bpos hb)).deriv]
  exact mul_neg_of_pos_of_neg
    (mul_pos (div_pos (mul_pos (by norm_num) B.pos) (B.bpos hb)) (Real.exp_pos _))
    (sub_neg.mpr (D.score_gt B hv hb hi))

lemma bounds (B : Branch v) (hb : b ∈ Ioo B.c (1/2)) (hi : D.inside v b) :
    B.a b < D.s ∧ B.a b*b < 33/1000 := by
  rcases le_or_gt b D.s with hsmall | hlarge
  · have hbs := hsmall.trans_lt D.hs.2
    have hbp := B.bpos hb
    refine ⟨(B.lt hb).trans_le hsmall, (B.prod_lt hb).trans ?_⟩
    nlinarith [sq_lt_sq' (by linarith : -(3/20) < b) hbs]
  have hd : b ∈ Ioo D.s (1/2) := ⟨hlarge,hb.2⟩
  have ha := (D.curve_gt B hd (hi hlarge)).2
  have he := (D.pts b hd).1
  exact ⟨ha.trans he.2.2.2.1, (mul_lt_mul_of_pos_right ha (B.bpos hb)).trans he.2.2.2.2⟩

end Data

namespace Data
variable (D : Data) {v b d : ℝ}

lemma inside_of_lt (hd : d < 1/2) (hbd : b < d) (hi : D.s < d → D.L d ≤ v) :
    D.inside v b := by
  intro hsb
  have hsd := hsb.trans hbd
  exact (D.mono ⟨hsb.le,hbd.trans hd⟩ ⟨hsd.le,hd⟩ hbd).trans_le (hi hsd)

/-- Compactness plus one-sided improvement forces the left endpoint to
be the only minimum of any closed subinterval of the interior branch. -/
lemma val_lt (B : Branch v) (hv : D.m < v) (hb : b ∈ Ioo B.c (1/2))
    (hd : d ∈ Ioo B.c (1/2)) (hbd : b < d) (hi : D.inside v d) :
    B.val b < B.val d := by
  have hsub : Icc b d ⊆ Ioo B.c (1/2) :=
    fun _ hx => ⟨hb.1.trans_le hx.1, hx.2.trans_lt hd.2⟩
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hbd.le)
    (B.contVal.mono hsub)
  have hix : D.inside v x := by
    rcases hx.2.eq_or_lt with he | hxd
    · exact he.symm ▸ hi
    exact D.inside_of_lt hd.2 hxd fun h => (hi h).le
  have heq : b = x := by
    refine hx.1.eq_or_lt.resolve_right fun hbx => ?_
    obtain ⟨y,hy,hy'⟩ := B.descend hb (hsub hx) hbx (D.radial_neg B hv (hsub hx) hix)
    exact hy'.not_ge (hmin ⟨hy.1.le, hy.2.le.trans hx.2⟩)
  obtain ⟨y,hy,hy'⟩ := B.descend hb hd hbd (D.radial_neg B hv hd hi)
  exact heq.symm ▸ (hmin ⟨hy.1.le,hy.2.le⟩).trans_lt hy'

lemma val_lt_limit (B : Branch v) (hv : D.m < v) (hb : b ∈ Ioo B.c (1/2))
    (hd : d ≤ 1/2) (hbd : b < d) (hi : ∀ x ∈ Ioo b d, D.inside v x)
    (ht : Tendsto B.val (𝓝[<] d) (𝓝 (energyAt v endpoint))) :
    B.val b < energyAt v endpoint := by
  obtain ⟨y,hby,hyd⟩ := exists_between hbd
  have hy : y ∈ Ioo B.c (1/2) := ⟨hb.1.trans hby,hyd.trans_le hd⟩
  refine (D.val_lt B hv hb hy hby (hi y ⟨hby,hyd⟩)).trans_le (ge_of_tendsto ht ?_)
  filter_upwards [Ioo_mem_nhdsLT hyd] with x hx
  exact (D.val_lt B hv hy ⟨hy.1.trans hx.1, hx.2.trans_le hd⟩ hx.1
    (hi x ⟨hby.trans hx.1,hx.2⟩)).le

lemma all_inside (hv : D.m < v)
    (hn : ¬ ∃ x ∈ Ioo D.s (1/2), D.L x = v) (hb : b < 1/2) : D.inside v b := by
  intro hsb
  by_contra! he
  have hsub : Icc D.s b ⊆ Ico D.s (1/2) := fun _ hx => ⟨hx.1,hx.2.trans_lt hb⟩
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hsb.le (D.cont.mono hsub)
    (show v ∈ Icc (D.L D.s) (D.L b) from ⟨(D.base.trans_lt hv).le,he⟩)
  have hsx : D.s < x := hx.1.lt_of_ne fun heq =>
    (D.base.trans_lt hv).ne ((congrArg D.L heq).trans hx')
  exact hn ⟨x,⟨hsx,hx.2.trans_lt hb⟩,hx'⟩

/-- Use the first equal-energy fiber if its index is attained. Otherwise
the decreasing branch runs to the endpoint. -/
lemma below (B : Branch v) (hv : D.m < v) (hb : b ∈ Ioo B.c (1/2))
    (hi : D.inside v b) : B.val b < energyAt v endpoint := by
  by_cases hex : ∃ x ∈ Ioo D.s (1/2), D.L x = v
  · obtain ⟨d,hd,hL⟩ := hex
    obtain ⟨hc, _, hval⟩ := D.curve_branch B hd hL
    have hbd : b < d := by
      by_contra! hdb
      have hsb := hd.1.trans_le hdb
      exact (hi hsb).not_ge (hL.symm.trans_le
        (D.mono.monotoneOn ⟨hd.1.le,hd.2⟩ ⟨hsb.le,hb.2⟩ hdb))
    have ht : ContinuousAt B.val d :=
      B.contVal.continuousAt (isOpen_Ioo.mem_nhds hc)
    refine D.val_lt_limit B hv hb hd.2.le hbd
      (fun _ hx => D.inside_of_lt hd.2 hx.2 (fun _ => hL.le)) ?_
    rw [← hval]
    exact ht.continuousWithinAt
  exact D.val_lt_limit B hv hb le_rfl hb.2 (fun _ hx => D.all_inside hv hex hx.2) B.tipVal

lemma improves (hv : D.m < v) : ∃ p ∈ domain, gap v p < 0 := by
  have ht : Tendsto D.L (𝓝[>] D.s) (𝓝 (D.L D.s)) := by
    refine (D.cont D.s ⟨le_rfl,D.half⟩).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (Ioo_mem_nhdsGT D.half) Ioo_subset_Ico_self
  obtain ⟨b,hb,hlt⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT D.half)).and
    (ht.eventually_lt_const (D.base.trans_lt hv))).exists
  obtain ⟨B⟩ := branch D.shape (D.pos.trans hv)
  have hc := (D.curve_gt B hb hlt).1
  exact ⟨(B.a b,b), (B.minimal hc).1.1, sub_neg.mpr (D.below B hv hc (fun _ => hlt))⟩

end Data

namespace Data
variable (D : Data) {v a b : ℝ}

lemma smaller (B : Branch v) (hv : D.m < v) (hb : b ∈ Ioo B.c (1/2))
    (hi : D.inside v b) {p : Param} (hp : p ∈ domain) (hz : z p < B.a b*b) :
    B.val b < energyAt v p := by
  have hlt := D.below B hv hb hi
  have h0 : 0 ≤ z p := mul_nonneg hp.1 (hp.1.trans hp.2.1)
  rcases h0.eq_or_lt with he | hpos
  · exact hlt.trans_le (((B.zero endpoint).mpr rfl).2 p ⟨hp, he.symm⟩)
  obtain ⟨x,hx,hbx,hxe⟩ := B.represent hb hpos hz
  refine lt_of_lt_of_le ?_ (B.compare hx hxe ⟨hp,rfl⟩)
  by_cases hix : D.inside v x
  · exact D.val_lt B hv hb hx hbx hix
  unfold inside at hix
  push Not at hix
  obtain ⟨hsx,hL⟩ := hix
  rcases hL.eq_or_lt with he | hgt
  · exact hlt.trans_eq (D.curve_branch B ⟨hsx,hx.2⟩ he.symm).2.2.symm
  obtain ⟨ha,hz'⟩ := D.bounds B hb hi
  exact hlt.trans (sub_pos.mp (D.beyond B hb hx hbx ha hz' hsx hgt))

lemma constrained_unique (B : Branch v) (hv : D.m < v) (hb : b ∈ Ioo B.c (1/2))
    (hi : D.inside v b) :
    uniqueMinOn (gaussian v) (constrained domain (B.a b*b)) (B.a b,b) := by
  have hmin := B.minimal hb
  intro p
  constructor
  · intro hp
    have hle := hp.2 _ ⟨hmin.1.1, le_refl (B.a b*b)⟩
    have hz : z p ≤ B.a b*b := hp.1.2
    have he := hz.eq_or_lt.resolve_right fun h => (D.smaller B hv hb hi hp.1.1 h).not_ge hle
    refine ((B.info b hb).2.2.2.1 p).mp ⟨⟨hp.1.1,he⟩, ?_⟩
    exact fun q hq => hle.trans (hmin.2 q hq)
  · rintro rfl
    refine ⟨⟨hmin.1.1,le_refl (B.a b*b)⟩, ?_⟩
    rintro q ⟨hq,hz⟩
    change z q ≤ B.a b*b at hz
    rcases hz.eq_or_lt with he | hlt
    · exact hmin.2 q ⟨hq,he⟩
    exact (D.smaller B hv hb hi hq hlt).le

lemma softAt_aux (B : Branch v) (hv : D.m < v) (hb : b ∈ Ioo B.c (1/2))
    (hi : D.inside v b) (he : a = B.a b)
    (hk' : 0 < deriv (fun x => kernel x (a,b)) v) : softAt v (a,b) := by
  subst a
  have hk := B.ker hb
  refine ⟨B.pos,hk,D.constrained_unique B hv hb hi,sub_neg.mpr (D.below B hv hb hi),
    D.radial_neg B hv hb hi,?_,(B.info b hb).2.2.2.2.2.2,
    tangent_pos B.pos (B.bpos hb) (B.lt hb) hk hk'⟩
  change deriv (productEnergy v (B.a b*b)) b = 0
  rw [tangent_deriv _ (B.bpos hb) (B.lt hb), hk, mul_zero]

lemma softAt_inside (hp : (a,b) ∈ interiorBand D.s D.A) : ∃ v, softAt v (a,b) := by
  obtain ⟨hd, hb, hv, hi⟩ := D.interior hp
  obtain ⟨hv₀,hk,hk',_⟩ := D.soft _ hd
  obtain ⟨B⟩ := branch D.shape hv₀
  obtain ⟨hc,he⟩ := B.classify (a := a) (b := b) hd.1 hd.2.1 hb hk
  exact ⟨D.S (a,b),D.softAt_aux B hv hc hi he hk'⟩

end Data

end A11

/-- R20–R23. Every interior soft point is the unique minimizer under
its product constraint. A boundary root can always be improved. -/
theorem a11 : a11Spec := by
  intro shape soft s m A L lT diag curve sep
  obtain ⟨S, hs, hanti⟩ := soft
  obtain ⟨hs₀,_,_,_,_,hc,hm,_,he,_,_,hp⟩ := curve
  have hs₁ : s < 3/20 := by linarith [diag.1.2]
  have hm₀ : 69/10 < m := by linarith [diag.2.1.1]
  let D : A11.Data := ⟨s,m,A,L,S,⟨hs₀,hs₁⟩,hm₀,diag.2.2.1,hc,hm,he,hp,sep,shape,hs,hanti⟩
  refine ⟨?_, ?_, fun _ hv => D.improves hv⟩
  · rintro ⟨a,b⟩ h
    exact D.softAt_inside h
  intro b hb
  obtain ⟨p,hp',hg⟩ := D.improves (D.inc hb)
  have heq : energyAt (L b) (A b,b) = energyAt (L b) endpoint :=
    sub_eq_zero.mp (hp b hb).2.2.2
  exact ⟨p,hp',(sub_neg.mp hg).trans_eq heq.symm⟩

end

end FivePointMonotone.Solutions.PhaseDiagram.Domain
