import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Root
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Eval

/-!
# Interval checks for normalized root charts

All arithmetic is evaluated by the fixed precision interval operations.
The evaluator supplies enclosures for the equations and their derivatives.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Root
open Fixed
open Arc (Cell real pt span hold_pt hold_span hold_sample)

structure Evaluator (sys : System) where
  HBox : Box → Box → Box → Box
  GBox : Box → Box → Box → Box
  HaBox : Box → Box → Box → Box
  HbBox : Box → Box → Box → Box
  HlBox : Box → Box → Box → Box
  GaBox : Box → Box → Box → Box
  GbBox : Box → Box → Box → Box
  GlBox : Box → Box → Box → Box
  hold_H : ∀ {A B L : Box} {a b l : ℝ}, Holds A a → Holds B b → Holds L l →
    Holds (HBox A B L) (sys.H a b l)
  hold_G : ∀ {A B L : Box} {a b l : ℝ}, Holds A a → Holds B b → Holds L l →
    Holds (GBox A B L) (sys.G a b l)
  hold_Ha : ∀ {A B L : Box} {a b l : ℝ}, Holds A a → Holds B b → Holds L l →
    Holds (HaBox A B L) (sys.Ha a b l)
  hold_Hb : ∀ {A B L : Box} {a b l : ℝ}, Holds A a → Holds B b → Holds L l →
    Holds (HbBox A B L) (sys.Hb a b l)
  hold_Hl : ∀ {A B L : Box} {a b l : ℝ}, Holds A a → Holds B b → Holds L l →
    Holds (HlBox A B L) (sys.Hl a b l)
  hold_Ga : ∀ {A B L : Box} {a b l : ℝ}, Holds A a → Holds B b → Holds L l →
    Holds (GaBox A B L) (sys.Ga a b l)
  hold_Gb : ∀ {A B L : Box} {a b l : ℝ}, Holds A a → Holds B b → Holds L l →
    Holds (GbBox A B L) (sys.Gb a b l)
  hold_Gl : ∀ {A B L : Box} {a b l : ℝ}, Holds A a → Holds B b → Holds L l →
    Holds (GlBox A B L) (sys.Gl a b l)

variable {sys : System}

namespace Evaluator
variable (ev : Evaluator sys)


def h₀ (c : Cell) := ev.HBox (pt c.a) (pt c.b) (pt c.l)
def g₀ (c : Cell) := ev.GBox (pt c.a) (pt c.b) (pt c.l)
def ha (c : Cell) := ev.HaBox c.X c.Y c.Z
def hb (c : Cell) := ev.HbBox c.X c.Y c.Z
def hl (c : Cell) := ev.HlBox c.X c.Y c.Z
def ga (c : Cell) := ev.GaBox c.X c.Y c.Z
def gb (c : Cell) := ev.GbBox c.X c.Y c.Z
def gl (c : Cell) := ev.GlBox c.X c.Y c.Z

def moveA (c : Cell) (dy : Box) : Box :=
  let p := pt c.p
  let q := pt c.q
  (-(p*(ev.h₀ c)+q*(ev.g₀ c)) + (1-(p*(ev.ha c)+q*(ev.ga c)))*span 0 c.u -
    (p*(ev.hb c)+q*(ev.gb c))*dy - (p*(ev.hl c)+q*(ev.gl c))*span 0 c.v)

def moveL (c : Cell) (dy : Box) : Box :=
  let r := pt c.r
  let t := pt c.t
  (-(r*(ev.h₀ c)+t*(ev.g₀ c)) - (r*(ev.ha c)+t*(ev.ga c))*span 0 c.u -
    (r*(ev.hb c)+t*(ev.gb c))*dy + (1-(r*(ev.hl c)+t*(ev.gl c)))*span 0 c.v)



def fits (x : Box) (r : ℤ) := (-pt r).le x && x.le (pt r)

def core (c : Cell) : Bool :=
  (pt c.u).pos && (pt c.d).pos && (pt c.v).pos &&
    (pt c.p*pt c.t-pt c.q*pt c.r).neg &&
    (pt c.p*(ev.ha c)+pt c.q*(ev.ga c)).pos &&
    ((ev.ha c)*(ev.gl c)-(ev.hl c)*(ev.ga c)).neg && ((ev.hb c)*(ev.ga c)-(ev.ha c)*(ev.gb c)).pos &&
    fits (ev.moveA c (span 0 c.d)) c.u && fits (ev.moveL c (span 0 c.d)) c.v

def checkTransfer (c e : Cell) : Bool :=
  fits (pt c.a + ev.moveA c (pt c.d) - pt e.a) e.u &&
  fits (pt c.l + ev.moveL c (pt c.d) - pt e.l) e.v

private lemma fit_le {X : Box} {x : ℝ} {r : ℤ} (hx : Holds X x) (h : fits X r = true) :
    |x| ≤ real r := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  exact abs_le.mpr ⟨(hold_pt r).neg.le hx h₁, hx.le (hold_pt r) h₂⟩

private lemma hold_zero_span {x : ℝ} {i : ℤ} (hx : |x| ≤ real i) : Holds (span 0 i) x :=
  hold_span (by simpa [real] using hx)

section
variable {c : Cell} {ha hb hl ga gb gl : ℝ}
  (hs : Slopes sys (real c.a) (real c.b) (real c.l) (real c.u) (real c.d) (real c.v)
    ha hb hl ga gb gl)

include hs

private lemma hold_slopes :
    Holds (ev.ha c) ha ∧ Holds (ev.hb c) hb ∧ Holds (ev.hl c) hl ∧
      Holds (ev.ga c) ga ∧ Holds (ev.gb c) gb ∧ Holds (ev.gl c) gl :=
  ⟨hold_sample ev.hold_Ha hs.ha', hold_sample ev.hold_Hb hs.hb', hold_sample ev.hold_Hl hs.hl',
    hold_sample ev.hold_Ga hs.ga', hold_sample ev.hold_Gb hs.gb', hold_sample ev.hold_Gl hs.gl'⟩

lemma moves {dx dy dz : ℝ} {Y : Box}
    (hx : |dx| ≤ real c.u) (hy : Holds Y dy) (hz : |dz| ≤ real c.v) :
    Holds ((ev.moveA c) Y)
      (stepA sys (real c.a) (real c.b) (real c.l) (real c.p) (real c.q) ha hb hl ga gb gl dx dy dz) ∧
    Holds ((ev.moveL c) Y)
      (stepL sys (real c.a) (real c.b) (real c.l) (real c.r) (real c.t) ha hb hl ga gb gl dx dy dz) := by
  obtain ⟨h₁,h₂,h₃,g₁,g₂,g₃⟩ := hold_slopes ev hs
  have hH := ev.hold_H (hold_pt c.a) (hold_pt c.b) (hold_pt c.l)
  have hG := ev.hold_G (hold_pt c.a) (hold_pt c.b) (hold_pt c.l)
  have hp := hold_pt c.p
  have hq := hold_pt c.q
  have hr := hold_pt c.r
  have ht := hold_pt c.t
  have hX := hold_zero_span hx
  have hZ := hold_zero_span hz
  constructor
  · exact (((((hp.mul hH).add (hq.mul hG)).neg.add
      ((Holds.one.sub ((hp.mul h₁).add (hq.mul g₁))).mul hX)).sub
      (((hp.mul h₂).add (hq.mul g₂)).mul hy))).sub (((hp.mul h₃).add (hq.mul g₃)).mul hZ)
  · exact (((((hr.mul hH).add (ht.mul hG)).neg.sub
      (((hr.mul h₁).add (ht.mul g₁)).mul hX)).sub
      (((hr.mul h₂).add (ht.mul g₂)).mul hy))).add
      ((Holds.one.sub ((hr.mul h₃).add (ht.mul g₃))).mul hZ)

end

theorem core_sound {c : Cell} (h : core ev c = true) :
    Valid sys (real c.a) (real c.b) (real c.l) (real c.u) (real c.d) (real c.v)
      (real c.p) (real c.q) (real c.r) (real c.t) := by
  simp only [core, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hu,hd⟩,hv⟩,hi⟩,hp⟩,hj⟩,hn⟩,hx⟩,hz⟩ := h
  refine ⟨(hold_pt _).positive hu, (hold_pt _).positive hd, (hold_pt _).positive hv,
    ((((hold_pt _).mul (hold_pt _)).sub ((hold_pt _).mul (hold_pt _))).negative hi).ne, ?_, ?_⟩
  · intro ha hb hl ga gb gl hs
    obtain ⟨h₁,h₂,h₃,g₁,g₂,g₃⟩ := hold_slopes ev hs
    exact ⟨(((hold_pt _).mul h₁).add ((hold_pt _).mul g₁)).positive hp,
      ((h₁.mul g₃).sub (h₃.mul g₁)).negative hj, ((h₂.mul g₁).sub (h₁.mul g₂)).positive hn⟩
  · intro ha hb hl ga gb gl hs dx dy dz hdx hdy hdz
    obtain ⟨h₁,h₂⟩ := moves ev hs hdx (hold_zero_span hdy) hdz
    exact ⟨fit_le h₁ hx, fit_le h₂ hz⟩

theorem checkTransfer_sound {c e : Cell} (h : checkTransfer ev c e = true) :
    Transfer sys (real c.a) (real c.b) (real c.l) (real c.u) (real c.d) (real c.v)
      (real c.p) (real c.q) (real c.r) (real c.t) (real e.a) (real e.l) (real e.u) (real e.v) := by
  intro ha hb hl ga gb gl hs dx dz hx hz
  obtain ⟨hx',hz'⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁,h₂⟩ := moves ev hs hx (hold_pt c.d) hz
  exact ⟨fit_le (((hold_pt _).add h₁).sub (hold_pt _)) hx',
    fit_le (((hold_pt _).add h₂).sub (hold_pt _)) hz'⟩

end Evaluator
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Root
