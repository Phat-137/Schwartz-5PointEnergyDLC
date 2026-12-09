import FivePointMonotone.Solutions.PhaseDiagram.Domain.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Enclosing the positive radial root

The radial function decreases in the depth. Two opposite corners therefore
bracket a zero at every intermediate depth, and convexity of the normalized
exponential sum identifies this zero with the specified positive root.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N12
open FivePointMonotone.PhaseDiagram.Domain Set Fixed
noncomputable section
variable {s l a b v : ℝ}

/-- The square stationarity equation has at most one nonnegative depth. -/
private lemma radial_anti (hv : 0 < v) (ha : 0 ≤ a) (hab : a < b) :
    radial b v < radial a v := by
  have hsq := pow_le_pow_left₀ ha hab.le 2
  have gmono {x y : ℝ} (hxy : x ≤ y) : gaussian v x ≤ gaussian v y :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hv.le)
  have h₁ : gaussian v (-b) < gaussian v (-a) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (neg_lt_neg hab) hv)
  unfold radial
  rw [sub_eq_add_neg, sub_eq_add_neg]
  apply add_lt_add_of_lt_of_le h₁
  apply neg_le_neg
  exact mul_le_mul (by linarith)
    (add_le_add (gmono hsq) (gmono (by linarith)))
    (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by linarith)

private def balance (s v : ℝ) : ℝ :=
  2 * s * (gaussian v (s + s^2) + gaussian v (s + 2*s^2 - 1))

private lemma radial_balance (s v : ℝ) :
    radial s v = gaussian v (-s) * (1 - balance s v) := by
  have aux (x : ℝ) : gaussian v (-s) * gaussian v (s + x) = gaussian v x := by
    unfold gaussian
    rw [← Real.exp_add]
    congr 1
    ring
  unfold radial balance
  rw [show s + 2*s^2 - 1 = s + (2*s^2 - 1) by ring, ← aux (s^2), ← aux (2*s^2-1)]
  ring

/-- By convexity in the exponent, below a root the normalized right hand
side lies strictly below one. Only the value at zero needs a strict bound. -/
private lemma radial_below (hs : 0 < s) (hs' : s < 1/4) (hv : 0 < v) (hvl : v < l)
    (hr : radial s l = 0) : 0 < radial s v := by
  have hl := hv.trans hvl
  rw [radial_balance] at hr ⊢
  have he : balance s l = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left (Real.exp_pos _).ne')).symm
  apply mul_pos (Real.exp_pos _)
  apply sub_pos.mpr
  let u := v / l
  have hu : 0 < u := div_pos hv hl
  have hu' : u < 1 := (div_lt_one hl).mpr hvl
  have hconv (x : ℝ) : gaussian v x ≤ (1-u) + u * gaussian l x := by
    have hc := convexOn_exp.2 (mem_univ 0) (mem_univ (l * x)) (sub_pos.mpr hu').le
      hu.le (sub_add_cancel 1 u)
    have hux : u * (l * x) = v * x := by
      rw [← mul_assoc, div_mul_cancel₀ _ hl.ne']
    simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, hux, gaussian] using hc
  calc
    balance s v ≤ 2 * s * (((1-u) + u * gaussian l (s+s^2)) +
        ((1-u) + u * gaussian l (s+2*s^2-1))) :=
      mul_le_mul_of_nonneg_left (add_le_add (hconv _) (hconv _)) (by positivity)
    _ = (1-u) * (4*s) + u * balance s l := by unfold balance; ring
    _ < (1-u) * 1 + u * balance s l :=
      add_lt_add_left (mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hu')) _
    _ = 1 := by rw [he]; ring

theorem radial_root_bounds {s l a b u v : ℝ} (hs : s ∈ Icc a b)
    (ha : 15/100 ≤ a) (hb : b ≤ 16/100) (hu : 62/10 ≤ u) (huv : u ≤ v) (_hv : v ≤ 7)
    (hl : 0 < l) (he : radial s l = 0) (hlo : 0 < radial b u) (hhi : radial a v < 0) :
    l ∈ Icc u v := by
  have hs₀ : 0 < s := by linarith only [hs.1, ha]
  have hs₁ : s < 1/4 := by linarith only [hs.2, hb]
  have hu₀ : 0 < u := by linarith only [hu]
  have h₁ : radial a v ≥ radial s v := by
    rcases hs.1.eq_or_lt with rfl | h
    · exact le_rfl
    exact (radial_anti (hu₀.trans_le huv) (by linarith only [ha]) h).le
  have h₂ : radial b u ≤ radial s u := by
    rcases hs.2.eq_or_lt with rfl | h
    · exact le_rfl
    exact (radial_anti hu₀ hs₀.le h).le
  have hc : Continuous (radial s) := by unfold radial gaussian; fun_prop
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc' huv hc.continuousOn
    (show (0:ℝ) ∈ Icc (radial s v) (radial s u) from
      ⟨h₁.trans hhi.le, hlo.le.trans h₂⟩)
  have hr₀ := hu₀.trans_le hr.1
  rcases lt_trichotomy l r with h | rfl | h
  · exact ((radial_below hs₀ hs₁ hl h hz).ne' he).elim
  · exact hr
  · exact ((radial_below hs₀ hs₁ hr₀ h he).ne' hz).elim

def radialD (s l : ℝ) : ℝ :=
  -s * gaussian l (-s) - 2*s * (s^2 * gaussian l (s^2) + (2*s^2-1) * gaussian l (2*s^2-1))

private lemma gaussian_deriv (l x : ℝ) :
    HasDerivAt (fun y => gaussian y x) (x * gaussian l x) l := by
  unfold gaussian
  convert ((hasDerivAt_id' l).mul_const x).exp using 1
  ring

theorem radial_deriv (s l : ℝ) : deriv (radial s) l = radialD s l :=
  ((gaussian_deriv l (-s)).sub (((gaussian_deriv l (s^2)).add
    (gaussian_deriv l (2*s^2-1))).const_mul (2*s))).deriv

private def dGaussBox (a b : Box) : Box := a * (b * a).exp

private lemma hold_dGauss {a b : Box} (hs : Holds a s) (hl : Holds b l) :
    Holds (dGaussBox a b) (s * gaussian l s) := hs.mul (hl.mul hs).exp

def radialDBox (a b : Box) : Box :=
  dGaussBox (-a) b - 2*a * (dGaussBox (a.pow 2) b + dGaussBox (2 * a.pow 2 - 1) b)

theorem hold_radialD {a b : Box} (hs : Holds a s) (hl : Holds b l) :
    Holds (radialDBox a b) (radialD s l) := by
  have h₁ := hold_dGauss (hs.pow 2) hl
  have h₂ := hold_dGauss ((Holds.two.mul (hs.pow 2)).sub Holds.one) hl
  exact (hold_dGauss hs.neg hl).sub ((Holds.two.mul hs).mul (h₁.add h₂))

def radialBox (a b : Box) : Box :=
  (b * -a).exp - 2*a*((b * a.pow 2).exp + (b*(2*a.pow 2-1)).exp)

theorem hold_radial {a b : Box} (hs : Holds a s) (hl : Holds b l) :
    Holds (radialBox a b) (radial s l) :=
  (hl.mul hs.neg).exp.sub ((Holds.two.mul hs).mul
    ((hl.mul (hs.pow 2)).exp.add (hl.mul ((Holds.two.mul (hs.pow 2)).sub Holds.one)).exp))

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N12
