import FivePointMonotone.Solutions.PhaseDiagram.Domain.N14.Analysis
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N14.FastExp

/-!
# Interval evaluation of the second-order comparison

Each test uses the value and gradient at the expansion point and bounds
the Hessian on the entire rectangle. The displacement in the first
coordinate may be eliminated when the first diagonal entry is positive.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N14
open FivePointMonotone.PhaseDiagram.Domain Set Fixed

structure Encloses (P : Weights Box) (R : Weights ℝ) : Prop where
  l : Holds P.l R.l
  t : Holds P.t R.t
  u : Holds P.u R.u
  v : Holds P.v R.v
  q : Holds P.q R.q

def sqRange (a : Box) : Box := ⟨0,(a.pow 2).hi,(a.pow 2).ok⟩

lemma hold_sqRange {a : Box} {x : ℝ} (ha : Holds a x) : Holds (sqRange a) (x^2) := by
  intro h
  exact ⟨by simpa [sqRange] using mul_nonneg (sq_nonneg x) Holds.spos.le, (ha.pow 2 h).2⟩

lemma four : Holds 4 4 := by change Holds (Box.lit 4) _; simpa using Holds.num 4
lemma sixteen : Holds 16 16 := by change Holds (Box.lit 16) _; simpa using Holds.num 16

section
variable (n : ℕ) (P : Weights Box)

def valBox (x : Box) :=
  (P.t + P.u*x) * fastExp (P.l*x) + P.v*(1+x).pow n

def dBox (x : Box) :=
  (P.l*(P.t + P.u*x) + P.u) * fastExp (P.l*x) + P.v*Box.lit n*(1+x).pow (n-1)

def ddBox (x : Box) :=
  P.l*(P.l*(P.t + P.u*x) + 2*P.u) * fastExp (P.l*x) +
    P.v*Box.lit n*Box.lit (n-1)*(1+x).pow (n-2)

def familyBox (a b : Box) :=
  2*valBox n P (-a) + 2*valBox n P (-b) + 4*valBox n P (a*b) +
    valBox n P (2*a.pow 2-1) + valBox n P (2*b.pow 2-1)

def testBox (s a b : Box) :=
  familyBox n P a b - familyBox n P s s + P.q*(a*b - 15/1000)

def gradBox (a b : Box) :=
  -2*dBox n P (-a) + 4*a*dBox n P (2*a.pow 2-1) + 4*b*dBox n P (a*b) + P.q*b

def pureBox (a b : Box) :=
  2*ddBox n P (-a) + 4*dBox n P (2*a.pow 2-1) + 16*a.pow 2*ddBox n P (2*a.pow 2-1) +
    4*b.pow 2*ddBox n P (a*b)

def mixedBox (a b : Box) := 4*dBox n P (a*b) + 4*a*b*ddBox n P (a*b) + P.q

def quadOK (f u v A B C x y : Box) : Bool :=
  (A.pos && (2*f-u.pow 2/A + 2*(v-u*B/A)*y + (C-B.pow 2/A)*sqRange y).pos) ||
  (2*f + 2*u*x + 2*v*y + A*sqRange x + 2*B*x*y + C*sqRange y).pos

def check (s a b a₀ b₀ : Box) : Bool :=
  quadOK (testBox n P s a₀ b₀) (gradBox n P a₀ b₀) (gradBox n P b₀ a₀)
    (pureBox n P a b) (mixedBox n P a b) (pureBox n P b a) (a-a₀) (b-b₀)
end

section
variable {P : Weights Box} {R : Weights ℝ} (hP : Encloses P R)
  {s a b a₀ b₀ : ℝ} {S' A B A₀ B₀ : Box} (n : ℕ)

include hP
private lemma hold_val (ha : Holds A a) : Holds (valBox n P A) (φ n R a) :=
  ((hP.t.add (hP.u.mul ha)).mul (hold_fastExp (hP.l.mul ha))).add
    (hP.v.mul ((Holds.one.add ha).pow n))

private lemma hold_d (ha : Holds A a) : Holds (dBox n P A) (dφ n R a) :=
  (((hP.l.mul (hP.t.add (hP.u.mul ha))).add hP.u).mul (hold_fastExp (hP.l.mul ha))).add
    ((hP.v.mul (Holds.num n)).mul ((Holds.one.add ha).pow (n-1)))

private lemma hold_dd (ha : Holds A a) : Holds (ddBox n P A) (ddφ n R a) :=
  ((hP.l.mul ((hP.l.mul (hP.t.add (hP.u.mul ha))).add (Holds.two.mul hP.u))).mul
    (hold_fastExp (hP.l.mul ha))).add
    (((hP.v.mul (Holds.num n)).mul (Holds.num (n-1))).mul ((Holds.one.add ha).pow (n-2)))

private lemma hold_family (ha : Holds A a) (hb : Holds B b) :
    Holds (familyBox n P A B) (familyEnergy (φ n R) (a,b)) :=
  ((((Holds.two.mul (hold_val hP n ha.neg)).add (Holds.two.mul (hold_val hP n hb.neg))).add
    (four.mul (hold_val hP n (ha.mul hb)))).add
    (hold_val hP n ((Holds.two.mul (ha.pow 2)).sub Holds.one))).add
    (hold_val hP n ((Holds.two.mul (hb.pow 2)).sub Holds.one))

private lemma hold_test (hs : Holds S' s) (ha : Holds A a) (hb : Holds B b) :
    Holds (testBox n P S' A B) (test n R s a b) := by
  have hc : Holds (15/1000) (15/1000) := by
    change Holds (Box.lit 15 / Box.lit 1000) _
    simpa using (Holds.num 15).div (Holds.num 1000)
  exact ((hold_family hP n ha hb).sub (hold_family hP n hs hs)).add
    (hP.q.mul ((ha.mul hb).sub hc))

private lemma hold_grad (ha : Holds A a) (hb : Holds B b) :
    Holds (gradBox n P A B) (grad n R a b) :=
  (((Holds.two.neg.mul (hold_d hP n ha.neg)).add
    ((four.mul ha).mul (hold_d hP n ((Holds.two.mul (ha.pow 2)).sub Holds.one)))).add
    ((four.mul hb).mul (hold_d hP n (ha.mul hb)))).add (hP.q.mul hb)

private lemma hold_pure (ha : Holds A a) (hb : Holds B b) :
    Holds (pureBox n P A B) (pure n R a b) := by
  have hx := (Holds.two.mul (ha.pow 2)).sub Holds.one
  exact (((Holds.two.mul (hold_dd hP n ha.neg)).add (four.mul (hold_d hP n hx))).add
    ((sixteen.mul (ha.pow 2)).mul (hold_dd hP n hx))).add
    ((four.mul (hb.pow 2)).mul (hold_dd hP n (ha.mul hb)))

private lemma hold_mixed (ha : Holds A a) (hb : Holds B b) :
    Holds (mixedBox n P A B) (mixed n R a b) :=
  ((four.mul (hold_d hP n (ha.mul hb))).add
    (((four.mul ha).mul hb).mul (hold_dd hP n (ha.mul hb)))).add hP.q

omit hP in
private lemma quad_sound {f u v C X Y : Box} {f' u' v' c x y : ℝ}
    (hf : Holds f f') (hu : Holds u u') (hv : Holds v v')
    (ha : Holds A a) (hb : Holds B b) (hc : Holds C c) (hx : Holds X x) (hy : Holds Y y)
    (h : quadOK f u v A B C X Y = true) : 0 < quad f' u' v' a b c x y := by
  simp only [quadOK, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hA,h⟩ | h
  · apply quad_pos (ha.positive hA)
    exact
      ((((Holds.two.mul hf).sub ((hu.pow 2).div ha)).add
        ((Holds.two.mul (hv.sub ((hu.mul hb).div ha))).mul hy)).add
          ((hc.sub ((hb.pow 2).div ha)).mul (hold_sqRange hy))).positive h
  exact (((((Holds.two.mul hf).add ((Holds.two.mul hu).mul hx)).add
    ((Holds.two.mul hv).mul hy)).add (ha.mul (hold_sqRange hx))).add
    (((Holds.two.mul hb).mul hx).mul hy)).add (hc.mul (hold_sqRange hy)) |>.positive h

omit hP in
private lemma holds_line (ha : Holds A a) (ha₀ : Holds A a₀)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : Holds A (a₀+r*(a-a₀)) := by
  intro h
  have h₁ := ha h
  have h₂ := ha₀ h
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁.1 hr.1.le,
      mul_le_mul_of_nonneg_left h₂.1 (sub_nonneg.mpr hr.2.le)]
  · linarith only [mul_le_mul_of_nonneg_left h₁.2 hr.1.le,
      mul_le_mul_of_nonneg_left h₂.2 (sub_nonneg.mpr hr.2.le)]

lemma check_sound (hs : Holds S' s) (ha : Holds A a) (hb : Holds B b)
    (ha₀ : Holds A₀ a₀) (hb₀ : Holds B₀ b₀) (ha' : Holds A a₀) (hb' : Holds B b₀)
    (h : check n P S' A B A₀ B₀ = true) : 0 < test n R s a b := by
  suffices 0 < test n R s (a₀+(a-a₀)) (b₀+(b-b₀)) by simpa using this
  apply compare_test
  intro r hr
  have hx := holds_line ha ha' hr
  have hy := holds_line hb hb' hr
  exact quad_sound (hold_test hP n hs ha₀ hb₀) (hold_grad hP n ha₀ hb₀)
    (hold_grad hP n hb₀ ha₀) (hold_pure hP n hx hy) (hold_mixed hP n hx hy)
    (hold_pure hP n hy hx) (ha.sub ha₀) (hb.sub hb₀) h
end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N14
