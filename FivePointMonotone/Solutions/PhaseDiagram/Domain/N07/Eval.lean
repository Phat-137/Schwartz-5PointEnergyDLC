import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Analytic
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.AnalyticMonotone
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.EvalExp

/-! # Rational interval evaluation of the endpoint equations -/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
open Fixed
set_option maxRecDepth 4096

namespace Eval

def expBox (a : Box) : Box :=
  let y := Arc.fastExp (a/2)
  y*y

def remainderPoly (j : ℕ) (a : Box) : Box :=
  Box.sum (fun i => a.pow i / Box.lit (i+j).factorial) 32

def remainderError (j : ℕ) : Box :=
  (⟨-2*4^32*S,2*4^32*S,true⟩ : Box) / Box.lit (32+j).factorial

def remainderRaw (j : ℕ) (a : Box) : Box :=
  let b := remainderPoly j a + remainderError j
  ⟨b.lo,b.hi,b.ok && a.ok && decide (-4*S ≤ a.lo ∧ a.hi ≤ 4*S)⟩

theorem hold_expBox {a : Box} {x : ℝ} (ha : Holds a x) :
    Holds (expBox a) (Real.exp x) := by
  have he := Arc.hold_fastExp (ha.div Holds.two)
  have hh := he.mul he
  rw [← Real.exp_add, show x/2+x/2=x by ring] at hh
  exact hh

theorem hold_remainderRaw {a : Box} {x : ℝ} (ha : Holds a x) (j : ℕ) :
    Holds (remainderRaw j a) (expRemainder j x) := by
  intro h
  change (((remainderPoly j a + remainderError j).ok && a.ok) &&
    decide (-4*S ≤ a.lo ∧ a.hi ≤ 4*S)) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have hx := ha h.1.2
  have hlo : -(4:ℝ)*S ≤ a.lo := by exact_mod_cast h.2.1
  have hhi : (a.hi:ℝ) ≤ 4*S := by exact_mod_cast h.2.2
  have hb : |x| ≤ 4 := by
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_right _ Holds.spos
    · exact hlo.trans hx.1
    · exact hx.2.trans hhi
  let p := ∑ i ∈ Finset.range 32, x^i / ((i+j).factorial : ℝ)
  have hp : Holds (remainderPoly j a) p :=
    Holds.sum _ fun i _ => (ha.pow i).div (Holds.num _)
  have herr := expRemainder_taylor_bound_four j hb
  have hf : (0:ℝ) < (32+j).factorial := by positivity
  have hr : (expRemainder j x-p)*(32+j).factorial ∈
      Set.Icc (-(2*4^32):ℝ) (2*4^32) := by
    change |expRemainder j x-p| ≤ _ at herr
    rw [abs_le] at herr
    constructor
    · exact (div_le_iff₀ hf).mp (by simpa only [neg_div] using herr.1)
    · exact (le_div_iff₀ hf).mp herr.2
  have he : Holds (remainderError j) (expRemainder j x-p) := by
    have ht := (Holds.input (-2*4^32*S) (2*4^32*S) hr
      (by norm_num [S]) (by norm_num [S])).div (Holds.num (32+j).factorial)
    rw [mul_div_cancel_right₀ _ hf.ne'] at ht
    exact ht
  have ht := (hp.add he) h.1.1
  simpa only [remainderRaw, add_sub_cancel] using ht

def remainderBox (j : ℕ) (a : Box) : Box :=
  let lower := remainderRaw j ⟨a.lo,a.lo,a.ok⟩
  let upper := remainderRaw j ⟨a.hi,a.hi,a.ok⟩
  ⟨lower.lo,upper.hi,lower.ok && upper.ok && a.ok⟩

private theorem hold_point (i : ℤ) (ok : Bool) :
    Holds ⟨i,i,ok⟩ ((i:ℝ)/S) := by
  intro _
  simp only [div_mul_cancel₀ _ Holds.spos.ne',le_refl,and_self]

theorem hold_remainderBox {a : Box} {x : ℝ} (ha : Holds a x) (j : ℕ) :
    Holds (remainderBox j a) (expRemainder j x) := by
  intro h
  change (((remainderRaw j ⟨a.lo,a.lo,a.ok⟩).ok &&
    (remainderRaw j ⟨a.hi,a.hi,a.ok⟩).ok) && a.ok) = true at h
  simp only [Bool.and_eq_true] at h
  have hx := ha h.2
  have hlo := hold_remainderRaw (hold_point a.lo a.ok) j h.1.1
  have hhi := hold_remainderRaw (hold_point a.hi a.ok) j h.1.2
  have h₀ : (a.lo:ℝ)/S ≤ x := (div_le_iff₀ Holds.spos).mpr hx.1
  have h₁ : x ≤ (a.hi:ℝ)/S := (le_div_iff₀ Holds.spos).mpr hx.2
  exact ⟨hlo.1.trans (mul_le_mul_of_nonneg_right
      (monotone_expRemainder j h₀) Holds.spos.le),
    (mul_le_mul_of_nonneg_right (monotone_expRemainder j h₁) Holds.spos.le).trans hhi.2⟩

end Eval

namespace Expr

def box (r d l : Box) : Expr → Box
  | .var .r => r
  | .var .d => d
  | .var .l => l
  | .nat n => Box.lit n
  | .half => 1/2
  | .add a b => box r d l a + box r d l b
  | .neg a => -box r d l a
  | .mul a b => box r d l a * box r d l b
  | .exp a => Eval.expBox (box r d l a)
  | .rem j a => Eval.remainderBox j (box r d l a)

theorem hold_box {R D L : Box} {r d l : ℝ} (e : Expr)
    (hr : Holds R r) (hd : Holds D d) (hl : Holds L l) :
    Holds (e.box R D L) (e.eval r d l) := by
  induction e with
  | var i => cases i <;> assumption
  | nat n => exact Holds.num n
  | half => exact Holds.one.div Holds.two
  | add a b ha hb => exact ha.add hb
  | neg a ha => exact ha.neg
  | mul a b ha hb => exact ha.mul hb
  | exp a ha => exact Eval.hold_expBox ha
  | rem j a ha => exact Eval.hold_remainderBox ha j

end Expr

namespace Eval

def HBox (r d l : Box) := hExpr.box r d l
def GBox (r d l : Box) := gExpr.box r d l
def HrBox (r d l : Box) := (hExpr.differentiate .r).box r d l
def HdBox (r d l : Box) := (hExpr.differentiate .d).box r d l
def HlBox (r d l : Box) := (hExpr.differentiate .l).box r d l
def GrBox (r d l : Box) := (gExpr.differentiate .r).box r d l
def GdBox (r d l : Box) := (gExpr.differentiate .d).box r d l
def GlBox (r d l : Box) := (gExpr.differentiate .l).box r d l

variable {R D L : Box} {r d l : ℝ}

theorem hold_H (hr : Holds R r) (hd : Holds D d) (hl : Holds L l) :
    Holds (HBox R D L) (H r d l) := hExpr.hold_box hr hd hl
theorem hold_G (hr : Holds R r) (hd : Holds D d) (hl : Holds L l) :
    Holds (GBox R D L) (G r d l) := gExpr.hold_box hr hd hl
theorem hold_Hr (hr : Holds R r) (hd : Holds D d) (hl : Holds L l) :
    Holds (HrBox R D L) (Hr r d l) := (hExpr.differentiate .r).hold_box hr hd hl
theorem hold_Hd (hr : Holds R r) (hd : Holds D d) (hl : Holds L l) :
    Holds (HdBox R D L) (Hd r d l) := (hExpr.differentiate .d).hold_box hr hd hl
theorem hold_Hl (hr : Holds R r) (hd : Holds D d) (hl : Holds L l) :
    Holds (HlBox R D L) (Hl r d l) := (hExpr.differentiate .l).hold_box hr hd hl
theorem hold_Gr (hr : Holds R r) (hd : Holds D d) (hl : Holds L l) :
    Holds (GrBox R D L) (Gr r d l) := (gExpr.differentiate .r).hold_box hr hd hl
theorem hold_Gd (hr : Holds R r) (hd : Holds D d) (hl : Holds L l) :
    Holds (GdBox R D L) (Gd r d l) := (gExpr.differentiate .d).hold_box hr hd hl
theorem hold_Gl (hr : Holds R r) (hd : Holds D d) (hl : Holds L l) :
    Holds (GlBox R D L) (Gl r d l) := (gExpr.differentiate .l).hold_box hr hd hl

end Eval
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
