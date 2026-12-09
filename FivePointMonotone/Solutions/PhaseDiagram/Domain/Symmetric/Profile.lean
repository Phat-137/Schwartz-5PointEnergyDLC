import FivePointMonotone.Solutions.PhaseDiagram.Domain.Bounds
import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Implicit differentiation of the soft exponent

We locate the normalized root u = s L(s) by signs on a fixed interval.
At this root the partial derivative with respect to u is strictly positive.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N09
open FivePointMonotone.PhaseDiagram.Domain Set Fixed Filter
open scoped Topology
noncomputable section

private def Ku (s u : ℝ) : ℝ :=
  1 + 4*s*(2*s - hatQ s*(1 + 2*s*u))*Real.exp (-hatQ s*u)

private def Ks (s u : ℝ) : ℝ :=
  4*(1+4*s*u)*Real.exp (-hatQ s*u) +
    4*s*(1+2*s*u)*(1/s^2+2)*u*Real.exp (-hatQ s*u)

private def qBox (a : Box) : Box := 1/a-1-2*a

private def kuBox (a b : Box) : Box :=
  1 + 4*a*(2*a - qBox a*(1+2*a*b))*(-qBox a*b).exp

private lemma four : Holds 4 4 := by
  change Holds (Box.lit 4) _
  simpa using Holds.num 4

section
variable {s u : ℝ} {a b : Box}

private lemma hold_Q (hs : Holds a s) : Holds (qBox a) (hatQ s) :=
  ((Holds.one.div hs).sub Holds.one).sub (Holds.two.mul hs)

private lemma hold_Ku (hs : Holds a s) (hu : Holds b u) : Holds (kuBox a b) (Ku s u) :=
  Holds.one.add (((four.mul hs).mul ((Holds.two.mul hs).sub
    ((hold_Q hs).mul (Holds.one.add ((Holds.two.mul hs).mul hu))))).mul
      ((hold_Q hs).neg.mul hu).exp)

private def kBox (a b : Box) : Box :=
  b - 1 + 4*a*(1+2*a*b)*(-qBox a*b).exp

private def ksBox (a b : Box) : Box :=
  4*(1+4*a*b)*(-qBox a*b).exp + 4*a*(1+2*a*b)*(1/a.pow 2+2)*b*(-qBox a*b).exp

private lemma hold_K (hs : Holds a s) (hu : Holds b u) : Holds (kBox a b) (hatK s u) :=
  (hu.sub Holds.one).add (((four.mul hs).mul
    (Holds.one.add ((Holds.two.mul hs).mul hu))).mul ((hold_Q hs).neg.mul hu).exp)

private lemma hold_Ks (hs : Holds a s) (hu : Holds b u) : Holds (ksBox a b) (Ks s u) := by
  have he := ((hold_Q hs).neg.mul hu).exp
  exact ((four.mul (Holds.one.add ((four.mul hs).mul hu))).mul he).add
    (((((four.mul hs).mul (Holds.one.add ((Holds.two.mul hs).mul hu))).mul
      ((Holds.one.div (hs.pow 2)).add Holds.two)).mul hu).mul he)

end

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


def slope (s u : ℝ) : ℝ := Ks s u / (Ku s u * s) + u / s^2

def slopeBox (a b : Box) : Box := ksBox a b / (kuBox a b * a) + b / a.pow 2

theorem hold_slope {a b : Box} {s u : ℝ} (hs : Holds a s) (hu : Holds b u) :
    Holds (slopeBox a b) (slope s u) :=
  ((hold_Ks hs hu).div ((hold_Ku hs hu).mul hs)).add (hu.div (hs.pow 2))

private lemma signs {s : ℝ} (hs : s ∈ Icc (143/1000) (158/1000)) :
    hatK s (99/100) < 0 ∧ 0 < hatK s 1 ∧ ∀ u ∈ Icc (99/100) 1, 0 < Ku s u := by
  have h := Holds.input (143*10^23) (158*10^23) hs (by norm_num [S]) (by norm_num [S])
  have hlo : Holds ⟨99*10^24,99*10^24,true⟩ (99/100) := by intro _; norm_num [S]
  refine ⟨(hold_K h hlo).negative (by decide +kernel),
    (hold_K h Holds.one).positive (by decide +kernel), ?_⟩
  intro u hu
  have hv := Holds.input (99*10^24) S hu (by norm_num [S]) (by norm_num [S])
  exact (hold_Ku h hv).positive (by decide +kernel)

private lemma bracket {L : ℝ → ℝ} {s : ℝ} (hL : softDiagonalProfile L)
    (hs : s ∈ Icc (143/1000) (158/1000)) : s*L s ∈ Icc (99/100) 1 := by
  have h₀ : 0 < s := by linarith only [hs.1]
  obtain ⟨ha, hb, _⟩ := signs hs
  have hc : Continuous (hatK s) := by unfold hatK; fun_prop
  obtain ⟨u, hu, hz⟩ := intermediate_value_Icc (by norm_num : (99/100:ℝ) ≤ 1)
    hc.continuousOn (show (0:ℝ) ∈ Icc (hatK s (99/100)) (hatK s 1) from ⟨ha.le,hb.le⟩)
  have hp : 0 < u := by linarith only [hu.1]
  have hq := (hL.2 s ⟨h₀,hs.2⟩).2.2.2 (u/s) (div_pos hp h₀)
  have hm : u/s = L s := hq.mp (by rw [normalized_k h₀, div_mul_cancel₀ _ h₀.ne', hz, mul_zero])
  rwa [← hm, mul_div_cancel₀ _ h₀.ne']

private lemma normalized_zero {L : ℝ → ℝ} (hL : softDiagonalProfile L)
    {s : ℝ} (hs : s ∈ Ioo 0 (158/1000)) : hatK s (s*L s) = 0 := by
  have h := (hL.2 s ⟨hs.1, hs.2.le⟩).2.1
  rw [normalized_k hs.1, mul_comm (L s) s] at h
  exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'

private lemma chain {s : ℝ} (hs : 0 < s) {u : ℝ → ℝ} {d : ℝ} (hu : HasDerivAt u d s) :
    HasDerivAt (fun t => hatK t (u t)) (Ks s (u s) + Ku s (u s)*d) s := by
  have h := hasDerivAt_id' s
  have hq : HasDerivAt (fun t => -hatQ t) (1/s^2+2) s := by
    unfold hatQ
    simp only [one_div]
    refine ((((h.inv hs.ne').sub_const 1).fun_sub (h.const_mul 2)).neg).congr_deriv ?_
    ring
  unfold hatK Ku Ks
  have h₁ := ((h.const_mul 4).fun_mul (((h.const_mul 2).fun_mul hu).const_add 1))
  refine ((hu.sub_const 1).fun_add (h₁.fun_mul (hq.fun_mul hu).exp)).congr_deriv ?_
  ring

theorem profile_deriv {L : ℝ → ℝ} {s : ℝ} (hL : softDiagonalProfile L)
    (hs : s ∈ Icc (143/1000) (158/1000)) (hs' : s < 158/1000) :
    (s*L s) ∈ Icc (99/100) 1 ∧ HasDerivAt L (-slope s (s*L s)) s := by
  have hbr := bracket hL hs
  have h₀ : 0 < s := by linarith only [hs.1]
  have hK := (signs hs).2.2 _ hbr
  have hd := (hL.1.differentiableAt (Ioo_mem_nhds h₀ hs')).hasDerivAt
  have hz : HasDerivAt (fun _ : ℝ => (0:ℝ))
      (Ks s (s*L s) + Ku s (s*L s)*(1*L s + s*deriv L s)) s := by
    refine (chain h₀ ((hasDerivAt_id' s).fun_mul hd)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h₀ hs'] with t ht using (normalized_zero hL ht).symm
  have he := hz.unique (hasDerivAt_const s (0:ℝ))
  refine ⟨hbr, hd.congr_deriv ?_⟩
  unfold slope
  field_simp
  linear_combination he

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N09
