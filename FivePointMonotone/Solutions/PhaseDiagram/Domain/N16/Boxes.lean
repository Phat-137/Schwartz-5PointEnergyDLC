import FivePointMonotone.Solutions.PhaseDiagram.Domain.N16.Parameters
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N16.Taylor

/-!
# Integer enclosures of the Gaussian gap and its derivatives

All coordinates in the certificate are in units of 10⁻⁷. The gradient
and Hessian use the same soft exponent box as the gap.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N16
open FivePointMonotone.PhaseDiagram.Domain Set Fixed

def grid (a b : ℕ) : Box := ⟨a*10^19, b*10^19,true⟩
def point (a : ℕ) := grid a a

def gaussBox (x : Box) := fastExp (lBox*x)
def energyBox (a b : Box) :=
  2*gaussBox (-a) + 2*gaussBox (-b) + 4*gaussBox (a*b) +
    gaussBox (2*a.pow 2-1) + gaussBox (2*b.pow 2-1)
def gapBox (a b : Box) := energyBox a b - energyBox sBox sBox

def gradBox (a b : Box) :=
  -2*lBox*gaussBox (-a) + 4*a*lBox*gaussBox (2*a.pow 2-1) + 4*b*lBox*gaussBox (a*b)

def pureBox (a b : Box) :=
  2*lBox*lBox*gaussBox (-a) + 4*lBox*(1+4*lBox*a.pow 2)*gaussBox (2*a.pow 2-1) +
    4*b.pow 2*lBox*lBox*gaussBox (a*b)

def mixedBox (a b : Box) := 4*lBox*(1+lBox*a*b)*gaussBox (a*b)

def sqRange (a : Box) : Box := ⟨0,(a.pow 2).hi,(a.pow 2).ok⟩

noncomputable section

def coord (a : ℕ) : ℝ := (a:ℝ) / 10^7

lemma coord_mono {a b : ℕ} (h : a ≤ b) : coord a ≤ coord b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

lemma coord_strict {a b : ℕ} (h : a < b) : coord a < coord b :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by norm_num)

lemma coord_nn (a : ℕ) : 0 ≤ coord a := by unfold coord; positivity

lemma hold_grid {a b : ℕ} {x : ℝ} (h : x ∈ Icc (coord a) (coord b)) :
    Holds (grid a b) x := by
  unfold grid
  refine Holds.input _ _ h ?_ ?_ <;> unfold coord S <;> push_cast <;> apply le_of_eq <;> ring

lemma hold_point (a : ℕ) : Holds (point a) (coord a) := hold_grid ⟨le_rfl,le_rfl⟩

variable {s l a b : ℝ} {A B : Box}

lemma hold_sqRange (ha : Holds A a) : Holds (sqRange A) (a^2) := by
  intro h
  exact ⟨by simpa [sqRange] using mul_nonneg (sq_nonneg a) Holds.spos.le, (ha.pow 2 h).2⟩

lemma hold_gauss (hl : Exponent l) (ha : Holds A a) : Holds (gaussBox A) (gaussian l a) :=
  hold_fastExp ((hold_expnt hl).mul ha)

lemma hold_energy (hl : Exponent l) (ha : Holds A a) (hb : Holds B b) :
    Holds (energyBox A B) (energyAt l (a,b)) :=
  ((((Holds.two.mul (hold_gauss hl ha.neg)).add (Holds.two.mul (hold_gauss hl hb.neg))).add
    (four.mul (hold_gauss hl (ha.mul hb)))).add
    (hold_gauss hl ((Holds.two.mul (ha.pow 2)).sub Holds.one))).add
    (hold_gauss hl ((Holds.two.mul (hb.pow 2)).sub Holds.one))

lemma hold_gap (hs : Depth s) (hl : Exponent l) (ha : Holds A a) (hb : Holds B b) :
    Holds (gapBox A B) (diagonalGap l s (a,b)) :=
  (hold_energy hl ha hb).sub (hold_energy hl (hold_depth hs) (hold_depth hs))

lemma hold_grad (hl : Exponent l) (ha : Holds A a) (hb : Holds B b) :
    Holds (gradBox A B) (grad l a b) :=
  let L := hold_expnt hl
  (((Holds.two.neg.mul L).mul (hold_gauss hl ha.neg)).add
    (((four.mul ha).mul L).mul (hold_gauss hl ((Holds.two.mul (ha.pow 2)).sub Holds.one)))).add
    (((four.mul hb).mul L).mul (hold_gauss hl (ha.mul hb)))

lemma hold_pure (hl : Exponent l) (ha : Holds A a) (hb : Holds B b) :
    Holds (pureBox A B) (pure l a b) :=
  let L := hold_expnt hl
  ((((Holds.two.mul L).mul L).mul (hold_gauss hl ha.neg)).add
    (((four.mul L).mul (Holds.one.add ((four.mul L).mul (ha.pow 2)))).mul
      (hold_gauss hl ((Holds.two.mul (ha.pow 2)).sub Holds.one)))).add
    ((((four.mul (hb.pow 2)).mul L).mul L).mul (hold_gauss hl (ha.mul hb)))

lemma hold_mixed (hl : Exponent l) (ha : Holds A a) (hb : Holds B b) :
    Holds (mixedBox A B) (mixed l a b) :=
  let L := hold_expnt hl
  ((four.mul L).mul (Holds.one.add ((L.mul ha).mul hb))).mul (hold_gauss hl (ha.mul hb))

lemma in_segment {x y lo hi r : ℝ} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi)
    (hr : r ∈ Icc (0:ℝ) 1) : x+r*(y-x) ∈ Icc lo hi := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr hr.2),
      mul_le_mul_of_nonneg_left hy.1 hr.1]
  · linarith only [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr hr.2),
      mul_le_mul_of_nonneg_left hy.2 hr.1]

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N16
