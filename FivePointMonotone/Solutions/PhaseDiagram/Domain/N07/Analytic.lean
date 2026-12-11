import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.AnalyticExp
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Derivatives

/-! # Endpoint coordinates and their exact partial derivatives -/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
open FivePointMonotone.PhaseDiagram.Domain
open FivePointMonotone.Foundation

inductive Coord where
  | r | d | l
  deriving DecidableEq

/-- Arithmetic expressions shared by the real and interval evaluations. -/
inductive Expr where
  | var : Coord → Expr
  | nat : ℕ → Expr
  | half : Expr
  | add : Expr → Expr → Expr
  | neg : Expr → Expr
  | mul : Expr → Expr → Expr
  | exp : Expr → Expr
  | rem : ℕ → Expr → Expr

namespace Expr

instance (n : ℕ) : OfNat Expr n := ⟨.nat n⟩
instance : Add Expr := ⟨.add⟩
instance : Neg Expr := ⟨.neg⟩
instance : Sub Expr := ⟨fun a b => a + -b⟩
instance : Mul Expr := ⟨.mul⟩

noncomputable def eval (r d l : ℝ) : Expr → ℝ
  | .var .r => r
  | .var .d => d
  | .var .l => l
  | .nat n => n
  | .half => 1/2
  | .add a b => eval r d l a + eval r d l b
  | .neg a => -eval r d l a
  | .mul a b => eval r d l a * eval r d l b
  | .exp a => Real.exp (eval r d l a)
  | .rem j a => expRemainder j (eval r d l a)

def differentiate (i : Coord) : Expr → Expr
  | .var j => if i = j then 1 else 0
  | .nat _ => 0
  | .half => 0
  | .add a b => differentiate i a + differentiate i b
  | .neg a => -differentiate i a
  | .mul a b => differentiate i a * b + a * differentiate i b
  | .exp a => a.exp * differentiate i a
  | .rem j a => (a.rem j - .nat j * a.rem (j+1)) * differentiate i a

noncomputable section

theorem continuous (e : Expr) :
    Continuous (fun p : ℝ × ℝ × ℝ => eval p.1 p.2.1 p.2.2 e) := by
  induction e with
  | var i => cases i <;> simp only [eval] <;> fun_prop
  | nat n => exact continuous_const
  | half => exact continuous_const
  | add a b ha hb => exact ha.add hb
  | neg a ha => exact ha.neg
  | mul a b ha hb => exact ha.mul hb
  | exp a ha => exact Real.continuous_exp.comp ha
  | rem j a ha =>
    exact (continuous_iff_continuousAt.mpr fun x =>
      (analytic_expRemainder j x).continuousAt).comp ha

theorem hasDeriv (e : Expr) (i : Coord) {r d l : ℝ → ℝ} {r' d' l' x : ℝ}
    (hr : HasDerivAt r r' x) (hd : HasDerivAt d d' x) (hl : HasDerivAt l l' x)
    (hir : r' = if i = .r then 1 else 0)
    (hid : d' = if i = .d then 1 else 0)
    (hil : l' = if i = .l then 1 else 0) :
    HasDerivAt (fun t => eval (r t) (d t) (l t) e)
      (eval (r x) (d x) (l x) (differentiate i e)) x := by
  induction e with
  | var j =>
    cases j
    · cases i <;> simpa [eval, differentiate, hir] using hr
    · cases i <;> simpa [eval, differentiate, hid] using hd
    · cases i <;> simpa [eval, differentiate, hil] using hl
  | nat n => exact hasDerivAt_const x (n:ℝ)
  | half => exact hasDerivAt_const x (1/2:ℝ)
  | add a b ha hb => exact ha.add hb
  | neg a ha => exact ha.neg
  | mul a b ha hb => exact ha.mul hb
  | exp a ha => exact ha.exp
  | rem j a ha => exact (der_expRemainder j _).comp x ha

theorem der_r (e : Expr) (r d l : ℝ) :
    HasDerivAt (fun t => eval t d l e) (eval r d l (differentiate .r e)) r := by
  exact hasDeriv e .r (hasDerivAt_id r) (hasDerivAt_const r d)
    (hasDerivAt_const r l) rfl rfl rfl

theorem der_d (e : Expr) (r d l : ℝ) :
    HasDerivAt (fun t => eval r t l e) (eval r d l (differentiate .d e)) d := by
  exact hasDeriv e .d (hasDerivAt_const d r) (hasDerivAt_id d)
    (hasDerivAt_const d l) rfl rfl rfl

theorem der_l (e : Expr) (r d l : ℝ) :
    HasDerivAt (fun t => eval r d t e) (eval r d l (differentiate .l e)) l := by
  exact hasDeriv e .l (hasDerivAt_const l r) (hasDerivAt_const l d)
    (hasDerivAt_id l) rfl rfl rfl

end
end Expr

def hExpr : Expr :=
  let r := Expr.var .r
  let d := Expr.var .d
  let l := Expr.var .l
  let b := Expr.half-d
  let a := r*d
  let v := l*d*(3-2*d)
  r*(-l*a).exp - 2*r*r*d*(l*(2*a*a-1)).exp -
    b*(-l*b).exp*(2+2*b*l*(3-2*d)*(-v).rem 1)

def gExpr : Expr :=
  let r := Expr.var .r
  let d := Expr.var .d
  let l := Expr.var .l
  let b := Expr.half-d
  let j₁ := -l*r
  let j₂ := l
  let j₃ := l*r*b
  let j₄ := 2*l*r*r*d
  let j₅ := l*(-2+2*d)
  (-4*l*r + 2*l*r*r*(-l).exp + 2*l*(-l*Expr.half).exp +
    2*j₁*j₁*(Expr.rem 2 (j₁*d)) +
    2*(-l*Expr.half).exp*j₂*j₂*(Expr.rem 2 (j₂*d)) +
    4*j₃*j₃*(Expr.rem 2 (j₃*d)) +
    (-l).exp*j₄*j₄*(Expr.rem 2 (j₄*d)) +
    (-l*Expr.half).exp*j₅*j₅*(Expr.rem 2 (j₅*d)))

noncomputable section

def H (r d l : ℝ) := hExpr.eval r d l
def G (r d l : ℝ) := gExpr.eval r d l
def Hr (r d l : ℝ) := (hExpr.differentiate .r).eval r d l
def Hd (r d l : ℝ) := (hExpr.differentiate .d).eval r d l
def Hl (r d l : ℝ) := (hExpr.differentiate .l).eval r d l
def Gr (r d l : ℝ) := (gExpr.differentiate .r).eval r d l
def Gd (r d l : ℝ) := (gExpr.differentiate .d).eval r d l
def Gl (r d l : ℝ) := (gExpr.differentiate .l).eval r d l

theorem continuous_H : Continuous (fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2) :=
  hExpr.continuous
theorem continuous_G : Continuous (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) :=
  gExpr.continuous

theorem der_Hr (r d l : ℝ) : HasDerivAt (fun t => H t d l) (Hr r d l) r :=
  hExpr.der_r r d l
theorem der_Hd (r d l : ℝ) : HasDerivAt (fun t => H r t l) (Hd r d l) d :=
  hExpr.der_d r d l
theorem der_Hl (r d l : ℝ) : HasDerivAt (H r d) (Hl r d l) l :=
  hExpr.der_l r d l
theorem der_Gr (r d l : ℝ) : HasDerivAt (fun t => G t d l) (Gr r d l) r :=
  gExpr.der_r r d l
theorem der_Gd (r d l : ℝ) : HasDerivAt (fun t => G r t l) (Gd r d l) d :=
  gExpr.der_d r d l
theorem der_Gl (r d l : ℝ) : HasDerivAt (G r d) (Gl r d l) l :=
  gExpr.der_l r d l

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
