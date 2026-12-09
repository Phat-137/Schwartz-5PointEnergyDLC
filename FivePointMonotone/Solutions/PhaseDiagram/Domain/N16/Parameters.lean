import FivePointMonotone.Solutions.PhaseDiagram.Domain.N16.FastExp

/-!
# Enclosure of the soft exponent

The signs of k at two rational exponents and uniqueness in softDiagonalProfile
suffice to enclose the soft exponent. We also verify the radial sign.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N16
open FivePointMonotone.PhaseDiagram.Domain Set Fixed

lemma four : Holds 4 4 := by change Holds (Box.lit 4) _; simpa using Holds.num 4

def sBox : Box := ⟨15095585984*10^15,15095585986*10^15,true⟩
def lBox : Box := ⟨659852651*10^18,659852653*10^18,true⟩

def kBox (s l : Box) :=
  (l*s-1)*(l * -s).exp + 4*s*(1+2*l*s.pow 2)*(l*(2*s.pow 2-1)).exp

noncomputable section
variable {s l : ℝ} {S' L' : Box}

def Depth (s : ℝ) := s ∈ Icc (15095585984/10^11) (15095585986/10^11)
def Exponent (l : ℝ) := l ∈ Icc (659852651/10^8) (659852653/10^8)

lemma hold_depth (hs : Depth s) : Holds sBox s :=
  Holds.input _ _ hs (by norm_num [S]) (by norm_num [S])

lemma hold_expnt (hl : Exponent l) : Holds lBox l :=
  Holds.input _ _ hl (by norm_num [S]) (by norm_num [S])

private lemma hold_k (hs : Holds S' s) (hl : Holds L' l) : Holds (kBox S' L') (k l s) :=
  (((hl.mul hs).sub Holds.one).mul (hl.mul hs.neg).exp).add
    (((four.mul hs).mul (Holds.one.add ((Holds.two.mul hl).mul (hs.pow 2)))).mul
      (hl.mul ((Holds.two.mul (hs.pow 2)).sub Holds.one)).exp)

lemma bracket (hs : Depth s) {L : ℝ → ℝ} (hp : softDiagonalProfile L) : Exponent (L s) := by
  have ha : Holds ⟨659852651*10^18,659852651*10^18,true⟩ (659852651/10^8) := by
    intro _; norm_num [S]
  have hb : Holds ⟨659852653*10^18,659852653*10^18,true⟩ (659852653/10^8) := by
    intro _; norm_num [S]
  have hlo := (hold_k (hold_depth hs) ha).negative (by decide +kernel)
  have hhi := (hold_k (hold_depth hs) hb).positive (by decide +kernel)
  have hc : Continuous (fun x => k x s) := by unfold k gaussian; fun_prop
  obtain ⟨r,hr,hz⟩ := intermediate_value_Icc
    (show (659852651/10^8:ℝ) ≤ 659852653/10^8 by norm_num) hc.continuousOn
      (show (0:ℝ) ∈ Icc (k (659852651/10^8) s) (k (659852653/10^8) s) from ⟨hlo.le,hhi.le⟩)
  have h : s ∈ Ioc (0:ℝ) (158/1000) := by
    constructor <;> linarith only [hs.1,hs.2]
  have he := ((hp.2 s h).2.2.2 r (by linarith only [hr.1])).mp hz
  exact he ▸ hr

lemma radial_pos (hs : Depth s) (hl : Exponent l) : 0 < radial s l := by
  have a := hold_depth hs
  have b := hold_expnt hl
  exact ((b.mul a.neg).exp.sub ((Holds.two.mul a).mul
    ((b.mul (a.pow 2)).exp.add (b.mul ((Holds.two.mul (a.pow 2)).sub Holds.one)).exp))).positive
    (by decide +kernel)

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N16
