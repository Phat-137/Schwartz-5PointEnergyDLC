import FivePointMonotone.Solutions.PhaseDiagram.Domain.N14.Eval

/-!
# Soft exponent and reduction to weighted tests

The signs of k at two rational exponents and uniqueness in softDiagonalProfile
suffice. Differentiation in the exponent makes the numerator of β another
weighted energy difference.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N14
open FivePointMonotone.PhaseDiagram.Domain Set Fixed

def sBox : Box := ⟨15095585984*10^15,15095585986*10^15,true⟩
def lBox : Box := ⟨659852651*10^18,659852653*10^18,true⟩

def kBox (s l : Box) :=
  (l*s-1)*(l * -s).exp + 4*s*(1+2*l*s.pow 2)*(l*(2*s.pow 2-1)).exp

def denBox (s l : Box) :=
  let A := 2*s.pow 2-1
  l*(s*(2-l*s)*(l * -s).exp + 4*s*(2*s.pow 2+(1+2*l*s.pow 2)*A)*(l*A).exp)

def kernelBox (n : ℕ) (s : Box) :=
  s * (Box.lit (n-1) * (1-s).pow (n-2)) - (1-s).pow (n-1) +
    4*s*(Box.lit n * (2*s.pow 2).pow (n-1))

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

def den (s l : ℝ) := l * deriv (fun x => k x s) l

private lemma gaussian_deriv (l x : ℝ) :
    HasDerivAt (fun y => gaussian y x) (x * gaussian l x) l := by
  exact ((hasDerivAt_id' l).mul_const x).exp.congr_deriv (by unfold gaussian; ring)

private lemma k_deriv (s l : ℝ) :
    deriv (fun x => k x s) l =
      s*(2-l*s)*gaussian l (-s) +
      4*s*(2*s^2+(1+2*l*s^2)*(2*s^2-1))*gaussian l (2*s^2-1) := by
  have h := hasDerivAt_id' l
  have h₁ := ((h.mul_const s).sub_const 1).fun_mul (gaussian_deriv l (-s))
  have h₂ := ((((h.const_mul 2).mul_const (s^2)).const_add 1).const_mul (4*s)).fun_mul
    (gaussian_deriv l (2*s^2-1))
  exact ((h₁.add h₂).congr_deriv (by ring)).deriv

lemma hold_den (hs : Holds S' s) (hl : Holds L' l) : Holds (denBox S' L') (den s l) := by
  unfold den
  rw [k_deriv]
  have hA := (Holds.two.mul (hs.pow 2)).sub Holds.one
  exact hl.mul (((hs.mul (Holds.two.sub (hl.mul hs))).mul (hl.mul hs.neg).exp).add
    (((four.mul hs).mul ((Holds.two.mul (hs.pow 2)).add
      ((Holds.one.add ((Holds.two.mul hl).mul (hs.pow 2))).mul hA))).mul (hl.mul hA).exp))

private lemma powerSum_self (n : ℕ) (x : ℝ) : powerSum n x x = n*x^(n-1) := by
  have e : powerSum n x x = ∑ j ∈ Finset.range n, x^j * x^(n-1-j) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e, geom_sum₂_self]

lemma hold_kernel (hs : Holds S' s) (n : ℕ) :
    Holds (kernelBox n S') (momentKernel n (square s)) := by
  have e : momentKernel n (square s) =
      s * (((n-1:ℕ):ℝ) * (1-s)^(n-2)) - (1-s)^(n-1) + 4*s*(n*(2*s^2)^(n-1)) := by
    simp only [momentKernel, square, powerSum_self, Nat.sub_sub]
    ring
  rw [e]
  have h := Holds.one.sub hs
  exact ((hs.mul ((Holds.num (n-1)).mul (h.pow (n-2)))).sub (h.pow (n-1))).add
    ((four.mul hs).mul ((Holds.num n).mul ((Holds.two.mul (hs.pow 2)).pow (n-1))))

def fluctuation (s l : ℝ) (p : Param) :=
  familyEnergy (fun x => x*gaussian l x) p - familyEnergy (fun x => x*gaussian l x) (square s)

private lemma energy_deriv (l : ℝ) (p : Param) :
    HasDerivAt (fun x => energyAt x p) (familyEnergy (fun x => x*gaussian l x) p) l :=
  (((((gaussian_deriv l (-p.1)).const_mul 2).add
    ((gaussian_deriv l (-p.2)).const_mul 2)).add
    ((gaussian_deriv l (p.1*p.2)).const_mul 4)).add
    (gaussian_deriv l (2*p.1^2-1))).add (gaussian_deriv l (2*p.2^2-1))

lemma beta_eq (s l : ℝ) (p : Param) : softBeta s l p = fluctuation s l p / den s l := by
  have h : deriv (fun x => -diagonalGap x s p) l = -fluctuation s l p :=
    ((energy_deriv l p).sub (energy_deriv l (square s))).neg.deriv
  rw [softBeta, h, neg_neg]
  rfl

lemma test_eq (n : ℕ) (s l t u v q : ℝ) (p : Param) (h : diagonalGap l s p = 0) :
    test n ⟨l,t,u,v,q⟩ s p.1 p.2 =
      u*fluctuation s l p + v*(momentAt n p - momentAt n (square s)) + q*(z p-15/1000) := by
  have e (r : Param) :
      familyEnergy (φ n ⟨l,t,u,v,q⟩) r = t*energyAt l r +
        u*familyEnergy (fun x => x*gaussian l x) r + v*momentAt n r := by
    unfold energyAt momentAt familyEnergy FivePointMonotone.Foundation.depthEnergy φ
    dsimp only
    ring
  unfold test fluctuation z
  rw [e, e]
  change energyAt l p - energyAt l (square s) = 0 at h
  rw [Prod.mk.eta, sub_eq_zero.mp h]
  ring

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N14
