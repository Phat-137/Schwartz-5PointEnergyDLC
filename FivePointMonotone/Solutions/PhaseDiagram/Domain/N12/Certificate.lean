import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.Eval
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N12.Analysis
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.RadialCover

/-!
# The fourteen interval checks for the radial cone and the three signs

All bounds use the same outward-rounded operations as the energy evaluator.
The grid for the input displacement, squared half-difference and slope
has denominator 10000.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N12
open FivePointMonotone.PhaseDiagram.Domain N09 Set Fixed

private def grid (a b : ℤ) : Box := ⟨a*10^22, b*10^22, true⟩
private def offsets := grid (-11) 7
private def widths := grid 0 2
private def ratios := grid 8000 33400

private def coneOK (J : Jet Box) : Bool :=
  let c := (4 : Box)/5
  J.mm.pos && (c*J.mm + J.mw).neg &&
    (c.pow 2 * J.mm + 2*c*J.mw + J.ww).pos

private def signsOK (s l m : Box) (P Q : Jet Box) : Bool :=
  let D := -l * radialDBox s l
  let a := 1 - 4*s
  let b := radialBox s (-1)
  D.pos && (P.ml*ratios + P.wl).pos &&
    ((4 - 8*(s+m) - P.ml*a/D)*ratios - P.wl*a/D).pos &&
    ((Q.m - P.ml*b/D)*ratios + Q.w - P.wl*b/D).neg

private def verify (t : Tile) : Bool :=
  let M := t.SB + offsets
  let P := GBox M widths t.LB
  let Q := GBox M widths (-1)
  coneOK P && signsOK t.SB t.LB M P Q

private theorem verified : tiles.all verify = true := by decide +kernel

noncomputable section
variable {s l m r : ℝ} {A B M : Box}

private lemma four : Holds 4 4 := by change Holds (Box.lit 4) _; simpa using Holds.num 4
private lemma five : Holds 5 5 := by change Holds (Box.lit 5) _; simpa using Holds.num 5
private lemma eight : Holds 8 8 := by change Holds (Box.lit 8) _; simpa using Holds.num 8

private lemma hold_mean (hs : Holds A s) (hm : Band s m) : Holds (A + offsets) m := by
  have hd : Holds offsets (m-s) := by
    unfold offsets grid
    exact Holds.input _ _ hm (by norm_num [S]) (by norm_num [S])
  simpa only [add_sub_cancel] using hs.add hd

private lemma hold_width {v : ℝ} (hv : Thin v) : Holds widths v := by
  unfold widths grid
  exact Holds.input _ _ hv (by norm_num [S]) (by norm_num [S])

private lemma hold_ratio (hr : r ∈ Icc (4/5) (167/50)) : Holds ratios r := by
  unfold ratios grid
  exact Holds.input _ _ hr (by norm_num [S]) (by norm_num [S])

private lemma cone_sound {P : Jet Box} {J : Jet ℝ}
    (hP : JetHolds P J) (ho : coneOK P = true) : ConeTest J := by
  simp only [coneOK, Bool.and_eq_true] at ho
  have hc := four.div five
  exact ⟨hP.mm.positive ho.1.1, ((hc.mul hP.mm).add hP.mw).negative ho.1.2,
    ((((hc.pow 2).mul hP.mm).add ((Holds.two.mul hc).mul hP.mw)).add hP.ww).positive ho.2⟩

private lemma signs_sound {P Q : Jet Box} {J K : Jet ℝ}
    (hs : Holds A s) (hl : Holds B l) (hm : Holds M m) (hr : Holds ratios r)
    (hP : JetHolds P J) (hQ : JetHolds Q K) (ho : signsOK A B M P Q = true) :
    SignTest s l m r J K := by
  simp only [signsOK, Bool.and_eq_true] at ho
  have hD := hl.neg.mul (hold_radialD hs hl)
  have ha := Holds.one.sub (four.mul hs)
  have hb := hold_radial hs Holds.one.neg
  have hZ := (four.sub (eight.mul (hs.add hm))).sub ((hP.ml.mul ha).div hD)
  have hN := hQ.m.sub ((hP.ml.mul hb).div hD)
  exact ⟨hD.positive ho.1.1.1, ((hP.ml.mul hr).add hP.wl).positive ho.1.1.2,
    ((hZ.mul hr).sub ((hP.wl.mul ha).div hD)).positive ho.1.2,
    (((hN.mul hr).add hQ.w).sub ((hP.wl.mul hb).div hD)).negative ho.2⟩

private lemma mean_range (hs : s ∈ Icc (15095/100000) (15778/100000)) (hm : Band s m) :
    m ∈ Icc (-(1/5)) (1/5) := by
  constructor <;> linarith only [hs.1,hs.2,hm.1,hm.2]

theorem checks (hs : s ∈ Icc (15095/100000) (15778/100000)) (hl : 0 < l)
    (hr : radial s l = 0) : Checks s l := by
  obtain ⟨T,hT,hS,hL,hl'⟩ := cover hs hl hr
  have ho := Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified T hT)
  constructor
  · intro x v hx hv
    exact cone_sound (hold_G (hold_mean hS hx) (hold_width hv) hL (mean_range hs hx) hv hl') ho.1
  · intro m x v y u r hm hx hv hy hu hratio
    exact signs_sound hS hL (hold_mean hS hm) (hold_ratio hratio)
      (hold_G (hold_mean hS hx) (hold_width hv) hL (mean_range hs hx) hv hl')
      (hold_G (hold_mean hS hy) (hold_width hu) Holds.one.neg (mean_range hs hy) hu
        (by norm_num)) ho.2

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N12
