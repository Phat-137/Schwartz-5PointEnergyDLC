import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Polys
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.PolyCheck

/-!
# Exact polynomial identities for the exterior derivative

Each row is evaluated in the integral coordinates x, y and w of
SignsCheck. Clearing the off-diagonal denominator and normalizing the
two sides verifies all coefficients, including the positive factors
removed from the last two rows.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open Set
noncomputable section

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

lemma initial_eq0 (a b c : ℝ) (hab : a < b) :
    5000000000 * d0 a b c 2 =
      poly p0 (1000*a+500*b-190) (1000*b-260) (1000*c+1400*b-660) := by
  have hd := (sub_pos.mpr hab).ne'
  norm_num [poly, horner, p0, d0, step, rate, kn]
  field_simp
  ring

lemma initial_eq1 (a b c : ℝ) (hab : a < b) :
    10000000000000000 * d0 a b c 3 =
      poly p1 (1000*a+500*b-190) (1000*b-260) (1000*c+1400*b-660) := by
  have hd := (sub_pos.mpr hab).ne'
  norm_num [poly, horner, p1, d0, step, rate, kn]
  field_simp
  ring

lemma initial_eq2 (a b c : ℝ) (hab : a < b) :
    10000000000000000000000 * d1 a b c 3 =
      poly p2 (1000*a+500*b-190) (1000*b-260) (1000*c+1400*b-660) := by
  have hd := (sub_pos.mpr hab).ne'
  norm_num [poly, horner, p2, d1, d0, step, rate, kn]
  field_simp
  ring

lemma initial_eq3 (a b c : ℝ) (hab : a < b) :
    5000000000000000000000000000 * d2 a b c 3 =
      poly p3 (1000*a+500*b-190) (1000*b-260) (1000*c+1400*b-660) := by
  have hd := (sub_pos.mpr hab).ne'
  norm_num [poly, horner, p3, d2, d1, d0, step, rate, kn]
  field_simp
  ring

lemma initial_eq4 (a b c : ℝ) (hab : a < b) :
    2000000000000000000000000000000000 * d3 a b c 3 =
      poly p4 (1000*a+500*b-190) (1000*b-260) (1000*c+1400*b-660) := by
  have hd := (sub_pos.mpr hab).ne'
  norm_num [poly, horner, p4, d3, d2, d1, d0, step, rate, kn]
  field_simp
  ring

lemma initial_eq5 (a b c : ℝ) (hab : a < b) :
    4000000000000000000000000000000000000000 * d3 a b c 4 =
      poly p5 (1000*a+500*b-190) (1000*b-260) (1000*c+1400*b-660) := by
  have hd := (sub_pos.mpr hab).ne'
  norm_num [poly, horner, p5, d3, d2, d1, d0, step, rate, kn]
  field_simp
  ring

lemma initial_eq6 (a b c : ℝ) (hab : a < b) :
    4000000000000000000000000000000000000000000 * d4 a b c 4 =
      (1+a) * poly p6 (1000*a+500*b-190) (1000*b-260) (1000*c+1400*b-660) := by
  have hd := (sub_pos.mpr hab).ne'
  norm_num [poly, horner, p6, d4, d3, d2, d1, d0, step, rate, kn]
  field_simp
  ring

lemma initial_eq7 (a b c : ℝ) (hab : a < b) :
    2000000000000000000000000000000000000000 * d5 a b c 3 =
      (a*(1+a)) * poly p7 (1000*a+500*b-190) (1000*b-260) (1000*c+1400*b-660) := by
  have hd := (sub_pos.mpr hab).ne'
  norm_num [poly, horner, p7, d5, d4, d3, d2, d1, d0, step, rate, kn]
  field_simp
  ring

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
