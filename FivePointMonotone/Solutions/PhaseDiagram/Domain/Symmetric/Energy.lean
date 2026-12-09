import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.Calculus
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.Cosh

/-!
# The energy in mean-depth and squared half-difference coordinates

With m = (a+b)/2 and w = ((b-a)/2)², the product is m²-w.
Using m directly removes the square root from every derivative formula.
The same expression below is applied to real numbers and to fixed-point boxes.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N09
open FivePointMonotone.PhaseDiagram.Domain Set

def energyJet {α : Type} [Zero α] [One α] [Neg α] [Add α] [Mul α]
    [OfNat α 2] [OfNat α 4] [OfNat α 16]
    (exp c₀ c₁ c₂ : α → α) (m w l : α) : Jet α :=
  let M := Jet.fst m
  let W := Jet.snd w
  let L := Jet.third l
  let M₂ := M.times M
  let B := (L.times L).times W
  let X := Jet.scale (-1) (L.times M)
  let Y := L.times (M₂.plus (Jet.scale (-1) W))
  let Z := L.times ((Jet.scale 2 (M₂.plus W)).plus (Jet.const (-1)))
  let T := Jet.scale 16 (B.times M₂)
  let P := (X.unary exp exp exp).times (B.unary c₀ c₁ c₂)
  let Q := Y.unary exp exp exp
  let R := (Z.unary exp exp exp).times (T.unary c₀ c₁ c₂)
  ((Jet.scale 4 P).plus (Jet.scale 4 Q)).plus (Jet.scale 2 R)

noncomputable section

def G := energyJet Real.exp C₀ C₁ C₂

def mean (p : Param) : ℝ := (p.1+p.2)/2

private lemma runs_C {f : ℝ → Jet ℝ} {t a b c : ℝ} (hf : Runs f t a b c)
    (hn : 0 ≤ (f t).v) : Runs (fun x => (f x).unary C₀ C₁ C₂) t a b c :=
  hf.unary _ (hasDerivAt_C₀ _ hn) (hasDerivAt_C₁ _ hn)

lemma runs_G {m w l : ℝ → ℝ} {t a b c : ℝ}
    (hm : HasDerivAt m a t) (hw : HasDerivAt w b t) (hl : HasDerivAt l c t)
    (hw₀ : 0 ≤ w t) : Runs (fun x => G (m x) (w x) (l x)) t a b c := by
  have M := Runs.fst (b := b) (c := c) hm
  have W := Runs.snd (a := a) (c := c) hw
  have L := Runs.third (a := a) (b := b) hl
  have M₂ := M.times M
  have B := (L.times L).times W
  have X := (L.times M).scale (-1)
  have Y := L.times (M₂.plus (W.scale (-1)))
  have Z := L.times (((M₂.plus W).scale 2).plus (Runs.const (-1)))
  have T := (B.times M₂).scale 16
  have hb : 0 ≤ l t * l t * w t := mul_nonneg (mul_self_nonneg _) hw₀
  have ht : 0 ≤ 16 * (l t * l t * w t * (m t * m t)) :=
    mul_nonneg (by norm_num) (mul_nonneg hb (mul_self_nonneg _))
  have P := X.exp.times (runs_C B hb)
  have R := Z.exp.times (runs_C T ht)
  exact ((P.scale 4).plus (Y.exp.scale 4)).plus (R.scale 2)

private lemma even_pair (x y : ℝ) :
    Real.exp x * C₀ (y^2) = (Real.exp (x+y)+Real.exp (x-y))/2 := by
  rw [C₀_sq, Real.cosh_eq, sub_eq_add_neg, Real.exp_add, Real.exp_add]
  ring

lemma energy_eq (l : ℝ) (p : Param) : energyAt l p = (G (mean p) (w p) l).v := by
  let m := mean p
  let r := (p.2-p.1)/2
  change energyAt l p = 4 * (Real.exp (-1 * (l*m)) * C₀ (l*l*w p)) +
    4 * Real.exp (l * (m*m + -1*w p)) +
    2 * (Real.exp (l*(2*(m*m+w p) + -1)) * C₀ (16*(l*l*w p*(m*m))))
  rw [show 16*(l*l*w p*(m*m)) = (4*l*m*r)^2 by dsimp [w,r]; ring,
    show l*l*w p = (l*r)^2 by dsimp [w,r]; ring, even_pair, even_pair]
  have ha : -1 * (l*m) + l*r = l*(-p.1) := by dsimp [m, mean, r]; ring
  have hb : -1 * (l*m) - l*r = l*(-p.2) := by dsimp [m, mean, r]; ring
  have hd : l * (m*m + -1*w p) = l*(p.1*p.2) := by dsimp [m, mean, w]; ring
  have hx : l*(2*(m*m+w p) + -1) + 4*l*m*r = l*(2*p.2^2-1) := by
    dsimp [m, mean, w, r]; ring
  have hy : l*(2*(m*m+w p) + -1) - 4*l*m*r = l*(2*p.1^2-1) := by
    dsimp [m, mean, w, r]; ring
  rw [ha, hb, hd, hx, hy]
  unfold energyAt familyEnergy FivePointMonotone.Foundation.depthEnergy gaussian
  ring

lemma energy_square (s l : ℝ) : energyAt l (square s) = (G s 0 l).v := by
  rw [energy_eq, show mean (square s) = s by dsimp [mean,square]; ring,
    show w (square s) = 0 by simp [w,square]]

/-- On the soft profile the first variation in the direction (δ,w) is
G_w times (w-2sδ). -/
lemma gradient_square {s l : ℝ} (hs : 0 < s) (hl : 0 < l)
    (hr : 0 ≤ radial s l) (hk : k l s = 0) :
    (G s 0 l).m = -(2*s)*(G s 0 l).w ∧ 0 ≤ (G s 0 l).w := by
  have hm : (G s 0 l).m = -4*l*radial s l := by
    simp only [G, energyJet, Jet.plus, Jet.scale, Jet.times, Jet.unary, Jet.const, Jet.fst,
      Jet.snd, Jet.third, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
      C₀_zero, C₁_zero, radial, gaussian, ← sq, neg_one_mul, mul_neg, sub_eq_add_neg]
    ring
  have hw : 2*s*(G s 0 l).w = 4*l*(radial s l + k l s) := by
    simp only [G, energyJet, Jet.plus, Jet.scale, Jet.times, Jet.unary, Jet.const, Jet.fst,
      Jet.snd, Jet.third, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
      C₀_zero, C₁_zero, radial, k, gaussian, ← sq, neg_one_mul, mul_neg, sub_eq_add_neg]
    ring
  rw [hk, add_zero] at hw
  constructor
  · rw [neg_mul, hw, hm]; ring
  · exact nonneg_of_mul_nonneg_right (hw.symm ▸ mul_nonneg (by positivity) hr)
      (by positivity : 0 < 2*s)

lemma gap_derivative {L : ℝ → ℝ} {s v : ℝ} (hL : HasDerivAt L (-v) s) (p : Param) :
    deriv (fun x => diagonalGap (L x) x p) s =
      -v * ((G (mean p) (w p) (L s)).l - (G s 0 (L s)).l) - (G s 0 (L s)).m := by
  have hw : 0 ≤ w p := by unfold w; positivity
  have h₁ := (runs_G (hasDerivAt_const s (mean p)) (hasDerivAt_const s (w p)) hL hw).v
  have h₂ := (runs_G (hasDerivAt_id' s) (hasDerivAt_const s (0:ℝ)) hL le_rfl).v
  unfold diagonalGap
  simp_rw [energy_square, energy_eq]
  exact ((h₁.sub h₂).congr_deriv (by ring)).deriv

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N09
