import FivePointMonotone.Solutions.PhaseDiagram.Domain.N10.Parameters
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.Profile

/-!
# Two enclosures along the soft branch

The slope is used in the dimensionless form -L'(s)/L(s)^2. Cancelling
the common factors of s before interval evaluation keeps both enclosures
narrow enough for a single polynomial on each depth interval.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N10
open FivePointMonotone.PhaseDiagram.Domain Set Fixed N09
noncomputable section

private def pt (n : ℤ) : Box := ⟨n,n,true⟩
private def endpointExp (a : Box) : Box :=
  let l := (pt a.lo).exp
  let h := (pt a.hi).exp
  ⟨l.lo,h.hi,a.ok && l.ok && h.ok⟩

private lemma exp_enclosure {a : Box} {x : ℝ} (h : Holds a x) :
    Holds (endpointExp a) (Real.exp x) := by
  have p (n : ℤ) : Holds (pt n) ((n:ℝ)/S) := by
    intro _
    rw [div_mul_cancel₀ _ Holds.spos.ne']
    exact ⟨le_rfl,le_rfl⟩
  intro ok
  simp only [endpointExp, Bool.and_eq_true] at ok
  obtain ⟨hl,hh⟩ := h ok.1.1
  exact ⟨(((p a.lo).exp ok.1.2).1.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ((div_le_iff₀ Holds.spos).mpr hl)) Holds.spos.le)),
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_div_iff₀ Holds.spos).mpr hh))
      Holds.spos.le).trans ((p a.hi).exp ok.2).2⟩

private def normSlope (s u : ℝ) : ℝ :=
  let e := Real.exp (-hatQ s*u)
  let ku := 1+4*s*(2*s-hatQ s*(1+2*s*u))*e
  let ks := 4*(1+4*s*u)*e+4*s*(1+2*s*u)*(1/s^2+2)*u*e
  1/u + ks*s/(ku*u^2)

private lemma norm_eq {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    normSlope s u = slope s u * (s/u)^2 := by
  let e := Real.exp (-hatQ s*u)
  let ku := 1+4*s*(2*s-hatQ s*(1+2*s*u))*e
  let ks := 4*(1+4*s*u)*e+4*s*(1+2*s*u)*(1/s^2+2)*u*e
  change 1/u + ks*s/(ku*u^2) = (ks/(ku*s)+u/s^2)*(s/u)^2
  rw [div_mul_eq_div_div, div_mul_eq_div_div]
  by_cases hk : ku = 0
  · rw [hk]; simp; field_simp
  field_simp
  ring

private def vBox (s u : Box) : Box :=
  let p := 1/s-1-2*s
  let e := endpointExp (-p*u)
  let ku := 1+4*s*(2*s-p*(1+2*s*u))*e
  let ks := 4*(1+4*s*u)*e+4*s*(1+2*s*u)*(1/s.pow 2+2)*u*e
  1/u + ks*s/(ku*u.pow 2)

private lemma norm_hold {s u : ℝ} {a b : Box} (hs : Holds a s) (hu : Holds b u) :
    Holds (vBox a b) (normSlope s u) := by
  have four : Holds 4 4 := by change Holds (Box.lit 4) _; simpa using Holds.num 4
  have p := ((Holds.one.div hs).sub Holds.one).sub (Holds.two.mul hs)
  have e := exp_enclosure (p.neg.mul hu)
  have t := Holds.one.add ((Holds.two.mul hs).mul hu)
  have ku := Holds.one.add (((four.mul hs).mul ((Holds.two.mul hs).sub (p.mul t))).mul e)
  have ks := ((four.mul (Holds.one.add ((four.mul hs).mul hu))).mul e).add
    (((((four.mul hs).mul t).mul ((Holds.one.div (hs.pow 2)).add Holds.two)).mul hu).mul e)
  exact (Holds.one.div hu).add ((ks.mul hs).div (ku.mul (hu.pow 2)))

private def U : Box := ⟨99*10^24,S,true⟩

private theorem fixed (n d : ℕ) : Holds (Box.lit n / Box.lit d) ((n:ℝ)/d) :=
  (Holds.num n).div (Holds.num d)

private lemma enclose {s u : ℝ} (hs : s ∈ Icc (143/1000) (158/1000))
    (hu : u ∈ Icc (99/100) 1) :
    ∃ b : Tile, Parameters b u (s/u) (slope s u*(s/u)^2)
      (s/u*Real.exp (u*(1+s))) (Real.exp (-hatQ s*u)/2) (u/s-2*s*u) ∧
      1/4+s^2-s ≤ b.tm*s := by
  have hs₀ : 0 < s := by linarith only [hs.1]
  have hu₀ : 0 < u := by linarith only [hu.1]
  rw [← norm_eq hs₀ hu₀]
  have hx : u/s-2*s*u-1/(2*(s/u)) = (u/s)/2-2*s*u := by field_simp; ring
  have hU : Holds U u := Holds.input _ _ hu (by norm_num [S]) (by norm_num [S])
  have five : Holds 5 5 := by change Holds (Box.lit 5) _; simpa using Holds.num 5
  rcases le_total s (151/1000) with h | h
  · have ha := Holds.input (143*10^23) (151*10^23)
      (show s ∈ Icc (143/1000) (151/1000) from ⟨hs.1,h⟩) (by norm_num [S]) (by norm_num [S])
    have hk := ha.div hU
    have hv := norm_hold ha hU
    have hr := hk.mul (exp_enclosure (hU.mul (Holds.one.add ha)))
    have hp := ((Holds.one.div ha).sub Holds.one).sub (Holds.two.mul ha)
    have hc := (exp_enclosure (hp.neg.mul hU)).div Holds.two
    have hq := (hU.div ha).sub ((Holds.two.mul ha).mul hU)
    have hX := ((hU.div ha).div Holds.two).sub ((Holds.two.mul ha).mul hU)
    refine ⟨loTile, ⟨Or.inl rfl,hu,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩,?_⟩
    · exact hs.1.trans (le_div_iff₀ hu₀ |>.mpr (mul_le_of_le_one_right hs₀.le hu.2))
    · simpa only [loTile, Nat.cast_ofNat] using hk.le (fixed 153 1000) (by decide +kernel)
    · simpa only [loTile, Nat.cast_ofNat] using (fixed 1018 1000).le hv (by decide +kernel)
    · simpa only [loTile, Nat.cast_ofNat] using hv.le (fixed 1050 1000) (by decide +kernel)
    · simpa only [loTile, Nat.cast_ofNat] using (fixed 443 1000).le hr (by decide +kernel)
    · simpa only [loTile, Nat.cast_ofNat] using hr.le (fixed 483 1000) (by decide +kernel)
    · positivity
    · simpa only [loTile, Nat.cast_ofNat, hatQ] using hc.le (fixed 261 100000) (by decide +kernel)
    · exact five.le hq (by decide +kernel)
    · simpa only [loTile, Nat.cast_ofNat] using hq.le (fixed 672 100) (by decide +kernel)
    · rw [hx]
      simpa only [loTile, Nat.cast_ofNat] using hX.le (fixed 322 100) (by decide +kernel)
    · dsimp [loTile]
      nlinarith only [hs.1, mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr h)]
  · have ha := Holds.input (151*10^23) (158*10^23)
      (show s ∈ Icc (151/1000) (158/1000) from ⟨h,hs.2⟩) (by norm_num [S]) (by norm_num [S])
    have hk := ha.div hU
    have hv := norm_hold ha hU
    have hr := hk.mul (exp_enclosure (hU.mul (Holds.one.add ha)))
    have hp := ((Holds.one.div ha).sub Holds.one).sub (Holds.two.mul ha)
    have hc := (exp_enclosure (hp.neg.mul hU)).div Holds.two
    have hq := (hU.div ha).sub ((Holds.two.mul ha).mul hU)
    have hX := ((hU.div ha).div Holds.two).sub ((Holds.two.mul ha).mul hU)
    refine ⟨hiTile, ⟨Or.inr rfl,hu,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩,?_⟩
    · exact h.trans (le_div_iff₀ hu₀ |>.mpr (mul_le_of_le_one_right hs₀.le hu.2))
    · simpa only [hiTile, Nat.cast_ofNat] using hk.le (fixed 160 1000) (by decide +kernel)
    · simpa only [hiTile, Nat.cast_ofNat] using (fixed 1028 1000).le hv (by decide +kernel)
    · simpa only [hiTile, Nat.cast_ofNat] using hv.le (fixed 1064 1000) (by decide +kernel)
    · simpa only [hiTile, Nat.cast_ofNat] using (fixed 471 1000).le hr (by decide +kernel)
    · simpa only [hiTile, Nat.cast_ofNat] using hr.le (fixed 509 1000) (by decide +kernel)
    · positivity
    · simpa only [hiTile, Nat.cast_ofNat,hatQ] using hc.le (fixed 353 100000) (by decide +kernel)
    · exact five.le hq (by decide +kernel)
    · simpa only [hiTile, Nat.cast_ofNat] using hq.le (fixed 633 100) (by decide +kernel)
    · rw [hx]
      simpa only [hiTile, Nat.cast_ofNat] using hX.le (fixed 302 100) (by decide +kernel)
    · dsimp [hiTile]
      nlinarith only [h, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs.2)]

theorem cover {s l : ℝ} (hs : s ∈ Icc (143/1000) (158/1000))
    (hu : s*l ∈ Icc (99/100) 1) :
    ∃ b : Tile, Parameters b (s*l) (1/l) (slope s (s*l)*(1/l)^2)
      (1/l*Real.exp (s*l*(1+s))) (Real.exp (s*l-l*(1-2*s^2))/2) (l*(1-2*s^2)) ∧
      1/4+s^2-s ≤ b.tm*s := by
  have hs₀ : 0 < s := by linarith only [hs.1]
  obtain ⟨b,h,hb⟩ := enclose hs hu
  rw [show s/(s*l) = 1/l by rw [div_mul_eq_div_div, div_self hs₀.ne'],
    show -hatQ s*(s*l) = s*l-l*(1-2*s^2) by unfold hatQ; field_simp; ring,
    show s*l/s-2*s*(s*l) = l*(1-2*s^2) by field_simp] at h
  exact ⟨b,h,hb⟩

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N10
