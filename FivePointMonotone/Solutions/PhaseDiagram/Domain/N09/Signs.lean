import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.Eval
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.Profile

/-!
# A finite certificate for two arbitrary points of the segment

Let δ = m - s and e = w - 2sδ. The first three signs rule out δ ≤ 0.
The remaining three are the coefficients, apart from one factor of s,
of the quadratic in (δ,e) used for the nesting inequality. The two jets
J and K may be evaluated at different points of the same rectangle.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N09
open Set Fixed

structure Signs (s v : ℝ) (J K : Jet ℝ) : Prop where
  mm : 0 < J.mm
  mw : J.mw < 0
  ww : 0 < J.ww
  d₂ : 0 < J.mm + 4*s*J.mw + 4*s*s*J.ww
  de : 0 < v*(K.ml+2*s*K.wl) + 2*s*J.mw + 4*s*s*J.ww
  e₂ : 0 < s*J.ww + v*K.wl

private def U : Box := ⟨99*10^24,S,true⟩
private def D : Box := ⟨-11*10^22,7*10^22,true⟩
private def W : Box := ⟨0,2*10^22,true⟩

private def passed (a : Box) : Bool :=
  let J := GBox (a+D) W (U/a)
  let v := slopeBox a U
  J.mm.pos && J.mw.neg && J.ww.pos &&
    (J.mm+4*a*J.mw+4*a*a*J.ww).pos &&
    (v*(J.ml+2*a*J.wl)+2*a*J.mw+4*a*a*J.ww).pos &&
    (a*J.ww+v*J.wl).pos

private def cell (n : ℕ) : Box := ⟨(143+n:ℤ)*10^23,(144+n:ℤ)*10^23,true⟩

set_option maxHeartbeats 2000000 in
private lemma checked : ((List.range 15).all fun i => passed (cell i)) = true := by
  decide +kernel

private lemma cover {s : ℝ} (hs : s ∈ Ico (143/1000) (158/1000)) :
    ∃ a : Box, Holds a s ∧ passed a = true := by
  let n := ⌊1000*s-143⌋₊
  have h₁ : (n:ℝ) ≤ 1000*s-143 := Nat.floor_le (by linarith only [hs.1])
  have h₂ : 1000*s-143 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hn : n < 15 := by
    have h : (n:ℝ) < 15 := by linarith only [h₁, hs.2]
    exact_mod_cast h
  refine ⟨cell n, ?_, List.all_eq_true.mp checked n (List.mem_range.mpr hn)⟩
  intro _
  simp only [cell, S]
  push_cast
  constructor <;> linarith only [h₁, h₂]

private lemma signs_of_box {a : Box} {s u : ℝ} {J K : Jet ℝ}
    (hs : Holds a s) (hu : Holds U u) (check : passed a = true)
    (hJ : JetHolds (GBox (a+D) W (U/a)) J) (hK : JetHolds (GBox (a+D) W (U/a)) K) :
    Signs s (slope s u) J K := by
  have four : Holds 4 4 := by change Holds (Box.lit 4) _; simpa using Holds.num 4
  have hv := hold_slope hs hu
  have f := ((four.mul hs).mul hs).mul hJ.ww
  simp only [passed, Bool.and_eq_true] at check
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := check
  exact ⟨hJ.mm.positive h₁, hJ.mw.negative h₂, hJ.ww.positive h₃,
    ((hJ.mm.add ((four.mul hs).mul hJ.mw)).add f).positive h₄,
    (((hv.mul (hK.ml.add ((Holds.two.mul hs).mul hK.wl))).add
      ((Holds.two.mul hs).mul hJ.mw)).add f).positive h₅,
    ((hs.mul hJ.ww).add (hv.mul hK.wl)).positive h₆⟩

lemma segment_signs {s l δ w : ℝ} (hs : s ∈ Ico (143/1000) (158/1000))
    (hu : s*l ∈ Icc (99/100) 1) (hδ : δ ∈ Icc (-(11/10000)) (7/10000))
    (hw : w ∈ Icc 0 (2/10000)) {t r : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioo (0:ℝ) 1) :
    Signs s (slope s (s*l)) (G (s+t*δ) (t*w) l) (G (s+r*δ) (r*w) l) := by
  obtain ⟨a, ha, check⟩ := cover hs
  have hU : Holds U (s*l) := Holds.input _ _ hu (by norm_num [S]) (by norm_num [S])
  have hs₀ : 0 < s := by linarith only [hs.1]
  have hl : Holds (U/a) l := by
    simpa only [mul_div_cancel_left₀ _ hs₀.ne'] using hU.div ha
  have hl' : l ∈ Icc (-8) 8 := by
    constructor
    · apply le_of_mul_le_mul_left _ hs₀
      linarith only [hs.1, hu.1]
    · apply le_of_mul_le_mul_left _ hs₀
      linarith only [hs.1, hu.2]
  have point (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      JetHolds (GBox (a+D) W (U/a)) (G (s+x*δ) (x*w) l) := by
    have hd : x*δ ∈ Icc (-(11/10000)) (7/10000) := by
      constructor
      · linarith only [mul_le_mul_of_nonneg_left hδ.1 hx.1.le, hx.2]
      · linarith only [mul_le_mul_of_nonneg_left hδ.2 hx.1.le, hx.2]
    have hy : x*w ∈ Icc 0 (2/10000) := ⟨mul_nonneg hx.1.le hw.1,
      (mul_le_of_le_one_left hw.1 hx.2.le).trans hw.2⟩
    have hm : s+x*δ ∈ Icc (-(1/5)) (1/5) := by
      constructor <;> linarith only [hd.1, hd.2, hs.1, hs.2]
    have hD : Holds D (x*δ) := Holds.input _ _ hd (by norm_num [S]) (by norm_num [S])
    have hW : Holds W (x*w) := Holds.input _ _ hy (by norm_num [S]) (by norm_num [S])
    exact hold_G (ha.add hD) hW hl hm hy hl'
  exact signs_of_box ha hU check (point t ht) (point r hr)

end FivePointMonotone.Solutions.PhaseDiagram.Domain.N09
