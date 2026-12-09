import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Boxes
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Criteria
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.EvalExp

/-!
# Enclosures of the implicit equations and the six partial derivatives

The derivative bounds are valid throughout a product of three closed
intervals. In particular, two mean-value points need not coincide.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open FivePointMonotone.PhaseDiagram.Domain FivePointMonotone.Foundation Fixed

namespace Eval

def gauss (l x : Box) := fastExp (l*x)
def hBox (x l : Box) := x*gauss l (-x) - 2*x.pow 2*gauss l (2*x.pow 2-1)
def kBox (x l : Box) :=
  (l*x-1)*gauss l (-x) + 4*x*(1+2*l*x.pow 2)*gauss l (2*x.pow 2-1)
def hLBox (x l : Box) :=
  x.pow 2*((2-4*x.pow 2)*gauss l (2*x.pow 2-1) - gauss l (-x))
def HBox (a b l : Box) := hBox a l - hBox b l
def GBox (a b l : Box) :=
  2*gauss l (-a) + 2*gauss l (-b) + 4*gauss l (a*b) +
    gauss l (2*a.pow 2-1) + gauss l (2*b.pow 2-1) -
    (6 + 3*gauss l (-(1/2)) + gauss l (-1))
def HaBox (a _b l : Box) := -kBox a l
def HbBox (_a b l : Box) := kBox b l
def HlBox (a b l : Box) := hLBox a l - hLBox b l
def GaBox (a b l : Box) :=
  2*l*(-gauss l (-a) + 2*b*gauss l (a*b) + 2*a*gauss l (2*a.pow 2-1))
def GbBox (a b l : Box) := GaBox b a l
def GlBox (a b l : Box) :=
  -2*a*gauss l (-a) - 2*b*gauss l (-b) + 4*a*b*gauss l (a*b) +
    (2*a.pow 2-1)*gauss l (2*a.pow 2-1) + (2*b.pow 2-1)*gauss l (2*b.pow 2-1) +
    (3/2)*gauss l (-(1/2)) + gauss l (-1)

private lemma three : Holds 3 3 := by change Holds (Box.lit 3) _; simpa using Holds.num 3
private lemma four : Holds 4 4 := by change Holds (Box.lit 4) _; simpa using Holds.num 4
private lemma six : Holds 6 6 := by change Holds (Box.lit 6) _; simpa using Holds.num 6

section
variable {A B L : Box} {a b l : ℝ}

private lemma hg (hl : Holds L l) (ha : Holds A a) :
    Holds (gauss L A) (gaussian l a) := hold_fastExp (hl.mul ha)

private lemma sq (ha : Holds A a) : Holds (2*A.pow 2-1) (2*a^2-1) :=
  (Holds.two.mul (ha.pow 2)).sub Holds.one

private lemma hh (ha : Holds A a) (hl : Holds L l) : Holds (hBox A L) (h l a) :=
  (ha.mul (hg hl ha.neg)).sub ((Holds.two.mul (ha.pow 2)).mul (hg hl (sq ha)))

private lemma hk (ha : Holds A a) (hl : Holds L l) : Holds (kBox A L) (k l a) :=
  (((hl.mul ha).sub Holds.one).mul (hg hl ha.neg)).add
    (((four.mul ha).mul (Holds.one.add ((Holds.two.mul hl).mul (ha.pow 2)))).mul (hg hl (sq ha)))

private lemma hhl (ha : Holds A a) (hl : Holds L l) : Holds (hLBox A L) (hL a l) :=
  (ha.pow 2).mul (((Holds.two.sub (four.mul (ha.pow 2))).mul (hg hl (sq ha))).sub (hg hl ha.neg))

lemma hold_H (ha : Holds A a) (hb : Holds B b) (hl : Holds L l) :
    Holds (HBox A B L) (H a b l) := (hh ha hl).sub (hh hb hl)

private lemma endpoint_energy (l : ℝ) :
    energyAt l endpoint = 6 + 3*gaussian l (-(1/2)) + gaussian l (-1) := by
  norm_num [energyAt, familyEnergy, depthEnergy, endpoint, gaussian]
  ring

lemma hold_G (ha : Holds A a) (hb : Holds B b) (hl : Holds L l) :
    Holds (GBox A B L) (G a b l) := by
  unfold G gap
  rw [endpoint_energy]
  exact (((((Holds.two.mul (hg hl ha.neg)).add (Holds.two.mul (hg hl hb.neg))).add
          (four.mul (hg hl (ha.mul hb)))).add (hg hl (sq ha))).add (hg hl (sq hb))).sub
    ((six.add (three.mul (hg hl (Holds.one.div Holds.two).neg))).add (hg hl Holds.one.neg))

lemma hold_Ha (ha : Holds A a) (_hb : Holds B b) (hl : Holds L l) :
    Holds (HaBox A B L) (Ha a b l) := (hk ha hl).neg

lemma hold_Hb (_ha : Holds A a) (hb : Holds B b) (hl : Holds L l) :
    Holds (HbBox A B L) (Hb a b l) := hk hb hl

lemma hold_Hl (ha : Holds A a) (hb : Holds B b) (hl : Holds L l) :
    Holds (HlBox A B L) (Hl a b l) := (hhl ha hl).sub (hhl hb hl)

lemma hold_Ga (ha : Holds A a) (hb : Holds B b) (hl : Holds L l) :
    Holds (GaBox A B L) (Ga a b l) :=
  (Holds.two.mul hl).mul (((hg hl ha.neg).neg.add ((Holds.two.mul hb).mul (hg hl (ha.mul hb)))).add
    ((Holds.two.mul ha).mul (hg hl (sq ha))))

lemma hold_Gb (ha : Holds A a) (hb : Holds B b) (hl : Holds L l) :
    Holds (GbBox A B L) (Gb a b l) := hold_Ga hb ha hl

lemma hold_Gl (ha : Holds A a) (hb : Holds B b) (hl : Holds L l) :
    Holds (GlBox A B L) (Gl a b l) :=
  (((((((Holds.two.neg.mul ha).mul (hg hl ha.neg)).sub ((Holds.two.mul hb).mul (hg hl hb.neg))).add
    (((four.mul ha).mul hb).mul (hg hl (ha.mul hb)))).add ((sq ha).mul (hg hl (sq ha)))).add
    ((sq hb).mul (hg hl (sq hb)))).add ((three.div Holds.two).mul (hg hl (Holds.one.div Holds.two).neg))).add
    (hg hl Holds.one.neg)

end
end Eval

open Eval

def Cell.Q (c : Cell) : Box :=
  -GlBox c.X c.Y c.Z * (c.Y-c.X) / (c.Z * HlBox c.X c.Y c.Z)

lemma hold_sample {c : Cell} {f : ℝ → ℝ → ℝ → ℝ} {F : Box → Box → Box → Box}
    {w : ℝ}
    (hf : ∀ {A B L : Box} {a b l : ℝ}, Holds A a → Holds B b → Holds L l →
      Holds (F A B L) (f a b l))
    (hs : Sample (real c.a) (real c.b) (real c.l) (real c.u) (real c.d) (real c.v) f w) :
    Holds (F c.X c.Y c.Z) w := by
  obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := hs
  exact hf (hold_span hx) (hold_span hy) (hold_span hz)

end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
