import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.Energy

/-! Differentiate at fixed competitor. The exponent derivative is expressed
as an energy with integrand x exp(l x), which allows direct evaluation of
the two pairs of exponentials even at vanishing product. -/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N10
open FivePointMonotone.PhaseDiagram.Domain
noncomputable section

def moment (l : ℝ) (p : Param) := familyEnergy (fun x => x * gaussian l x) p

private lemma energy_derivative {L : ℝ → ℝ} {s v : ℝ} (hd : HasDerivAt L (-v) s) (p : Param) :
    HasDerivAt (fun x => energyAt (L x) p) (-v * moment (L s) p) s := by
  have h (y : ℝ) : HasDerivAt (fun x => gaussian (L x) y)
      (Real.exp (L s*y)*(-v*y)) s := (hd.mul_const y).exp
  have h₁ := ((h (-p.1)).const_mul 2).fun_add ((h (-p.2)).const_mul 2)
  have h₂ := (h₁.fun_add ((h (p.1*p.2)).const_mul 4)).fun_add (h (2*p.1^2-1))
  refine (h₂.fun_add (h (2*p.2^2-1))).congr_deriv ?_
  unfold moment familyEnergy FivePointMonotone.Foundation.depthEnergy gaussian
  ring

private lemma square_derivative {L : ℝ → ℝ} {s v : ℝ} (hd : HasDerivAt L (-v) s) :
    HasDerivAt (fun x => energyAt (L x) (square x))
      (-v * moment (L s) (square s) - 4*L s*radial s (L s)) s := by
  have t := hasDerivAt_id' s
  have f := (hd.fun_mul t.fun_neg).exp
  have g := (hd.fun_mul (t.fun_mul t)).exp
  have h := (hd.fun_mul (((t.fun_pow 2).const_mul 2).sub_const 1)).exp
  have h₁ := ((f.const_mul 2).fun_add (f.const_mul 2)).fun_add (g.const_mul 4)
  refine ((h₁.fun_add h).fun_add h).congr_deriv ?_
  simp only [moment, familyEnergy, FivePointMonotone.Foundation.depthEnergy, square, radial,
    gaussian, Nat.cast_ofNat, Nat.reduceSub, pow_one, ← sq]
  ring

lemma derivative {L : ℝ → ℝ} {s v : ℝ} (hd : HasDerivAt L (-v) s) (p : Param) :
    deriv (fun x => diagonalGap (L x) x p) s =
      -v*(moment (L s) p - moment (L s) (square s)) + 4*L s*radial s (L s) := by
  exact (((energy_derivative hd p).fun_sub (square_derivative hd)).congr_deriv (by ring)).deriv

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N10
