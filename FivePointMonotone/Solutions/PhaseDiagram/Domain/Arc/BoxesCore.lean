import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Eval

/-!
# Checks for one chart and its common endpoint with the next chart

The preconditioned Newton displacement is evaluated at the centre. All
derivatives in its variation are taken over the whole chart. For the
right endpoint we can use the exact displacement d in the b coordinate.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open Fixed Eval

namespace Cell

def h₀ (c : Cell) := HBox (pt c.a) (pt c.b) (pt c.l)
def g₀ (c : Cell) := GBox (pt c.a) (pt c.b) (pt c.l)
def ha (c : Cell) := HaBox c.X c.Y c.Z
def hb (c : Cell) := HbBox c.X c.Y c.Z
def hl (c : Cell) := HlBox c.X c.Y c.Z
def ga (c : Cell) := GaBox c.X c.Y c.Z
def gb (c : Cell) := GbBox c.X c.Y c.Z
def gl (c : Cell) := GlBox c.X c.Y c.Z

def moveA (c : Cell) (dy : Box) : Box :=
  let p := pt c.p
  let q := pt c.q
  (-(p*c.h₀+q*c.g₀) + (1-(p*c.ha+q*c.ga))*span 0 c.u -
    (p*c.hb+q*c.gb)*dy - (p*c.hl+q*c.gl)*span 0 c.v)

def moveL (c : Cell) (dy : Box) : Box :=
  let r := pt c.r
  let t := pt c.t
  (-(r*c.h₀+t*c.g₀) - (r*c.ha+t*c.ga)*span 0 c.u -
    (r*c.hb+t*c.gb)*dy + (1-(r*c.hl+t*c.gl))*span 0 c.v)

def broad (c : Cell) : Bool :=
  c.X.pos && c.X.lt c.Y && (c.X+c.Y).lt (1/2) &&
    c.X.le (151/1000) && (c.X*c.Y).lt (33/1000) && c.Z.pos && c.hl.pos

end Cell

def fits (x : Box) (r : ℤ) := (-pt r).le x && x.le (pt r)

def core (c : Cell) : Bool :=
  (pt c.u).pos && (pt c.d).pos && (pt c.v).pos &&
    (pt c.p*pt c.t-pt c.q*pt c.r).neg &&
    (pt c.p*c.ha+pt c.q*c.ga).pos &&
    (c.ha*c.gl-c.hl*c.ga).neg && (c.hb*c.ga-c.ha*c.gb).neg &&
    fits (c.moveA (span 0 c.d)) c.u && fits (c.moveL (span 0 c.d)) c.v && c.broad

def checkTransfer (c e : Cell) : Bool :=
  fits (pt c.a + c.moveA (pt c.d) - pt e.a) e.u &&
  fits (pt c.l + c.moveL (pt c.d) - pt e.l) e.v

private lemma fit_le {X : Box} {x : ℝ} {r : ℤ} (hx : Holds X x) (h : fits X r = true) :
    |x| ≤ real r := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  exact abs_le.mpr ⟨(hold_pt r).neg.le hx h₁, hx.le (hold_pt r) h₂⟩

private lemma hold_zero_span {x : ℝ} {i : ℤ} (hx : |x| ≤ real i) : Holds (span 0 i) x :=
  hold_span (by simpa [real] using hx)

section
variable {c : Cell} {ha hb hl ga gb gl : ℝ}
  (hs : Slopes (real c.a) (real c.b) (real c.l) (real c.u) (real c.d) (real c.v)
    ha hb hl ga gb gl)

include hs

private lemma hold_slopes :
    Holds c.ha ha ∧ Holds c.hb hb ∧ Holds c.hl hl ∧
      Holds c.ga ga ∧ Holds c.gb gb ∧ Holds c.gl gl :=
  ⟨hold_sample hold_Ha hs.ha', hold_sample hold_Hb hs.hb', hold_sample hold_Hl hs.hl',
    hold_sample hold_Ga hs.ga', hold_sample hold_Gb hs.gb', hold_sample hold_Gl hs.gl'⟩

private lemma moves {dx dy dz : ℝ} {Y : Box}
    (hx : |dx| ≤ real c.u) (hy : Holds Y dy) (hz : |dz| ≤ real c.v) :
    Holds (c.moveA Y)
      (stepA (real c.a) (real c.b) (real c.l) (real c.p) (real c.q) ha hb hl ga gb gl dx dy dz) ∧
    Holds (c.moveL Y)
      (stepL (real c.a) (real c.b) (real c.l) (real c.r) (real c.t) ha hb hl ga gb gl dx dy dz) := by
  obtain ⟨h₁,h₂,h₃,g₁,g₂,g₃⟩ := hold_slopes hs
  have hH := hold_H (hold_pt c.a) (hold_pt c.b) (hold_pt c.l)
  have hG := hold_G (hold_pt c.a) (hold_pt c.b) (hold_pt c.l)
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

theorem core_sound {c : Cell} (h : core c = true) :
    Valid (real c.a) (real c.b) (real c.l) (real c.u) (real c.d) (real c.v)
      (real c.p) (real c.q) (real c.r) (real c.t) := by
  simp only [core, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hu,hd⟩,hv⟩,hi⟩,hp⟩,hj⟩,hn⟩,hx⟩,hz⟩,_⟩ := h
  refine ⟨(hold_pt _).positive hu, (hold_pt _).positive hd, (hold_pt _).positive hv,
    ((((hold_pt _).mul (hold_pt _)).sub ((hold_pt _).mul (hold_pt _))).negative hi).ne, ?_, ?_⟩
  · intro ha hb hl ga gb gl hs
    obtain ⟨h₁,h₂,h₃,g₁,g₂,g₃⟩ := hold_slopes hs
    exact ⟨(((hold_pt _).mul h₁).add ((hold_pt _).mul g₁)).positive hp,
      ((h₁.mul g₃).sub (h₃.mul g₁)).negative hj, ((h₂.mul g₁).sub (h₁.mul g₂)).negative hn⟩
  · intro ha hb hl ga gb gl hs dx dy dz hdx hdy hdz
    obtain ⟨h₁,h₂⟩ := moves hs hdx (hold_zero_span hdy) hdz
    exact ⟨fit_le h₁ hx, fit_le h₂ hz⟩

theorem checkTransfer_sound {c e : Cell} (h : checkTransfer c e = true) :
    Transfer (real c.a) (real c.b) (real c.l) (real c.u) (real c.d) (real c.v)
      (real c.p) (real c.q) (real c.r) (real c.t) (real e.a) (real e.l) (real e.u) (real e.v) := by
  intro ha hb hl ga gb gl hs dx dz hx hz
  obtain ⟨hx',hz'⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁,h₂⟩ := moves hs hx (hold_pt c.d) hz
  exact ⟨fit_le (((hold_pt _).add h₁).sub (hold_pt _)) hx',
    fit_le (((hold_pt _).add h₂).sub (hold_pt _)) hz'⟩

end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
