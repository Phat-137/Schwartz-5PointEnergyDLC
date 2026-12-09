import FivePointMonotone.Solutions.PhaseDiagram.Domain.N10.Parameters
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N10.Taylor

/-!
# The first pair of exponentials and the product term

Here u = l s, k = 1/l, t = l(m-s), z = l²(s²-ab), r = l(b-a)/2,
V = -L'(s)/l². Thus r² = z + (2u+t)t. We multiply the whole test by
exp(t) to use the even series without a decreasing exponential factor.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N10
open Set Real
noncomputable section

def partA (u V t z r : ℝ) :=
  2*u*(cosh r - exp t*(1-t+r^2/2)) +
    V*j t z*(u*exp t-(u+t)*cosh r+r*sinh r)

def partB (u k V ρ t z : ℝ) :=
  ρ*exp t*(2*u*((exp (-(k*z))-1)/k+j t z) +
    V*j t z*(u^2*(exp (-(k*z))-1)-z*exp (-(k*z))))

variable {b : Tile} {u k V ρ C q t z r : ℝ}

lemma tile_facts (hb : b = loTile ∨ b = hiTile) :
    0 < b.kl ∧ b.kh ≤ 1 ∧ 1 ≤ b.vl ∧ b.vh ≤ 11/10 ∧
    0 < b.rl ∧ b.tm ≤ 1 ∧ 6 ≤ b.Q ∧ b.Q ≤ 7 ∧ 2 ≤ b.X := by
  rcases hb with rfl | rfl <;> norm_num [loTile,hiTile]

lemma lower_A (h : Parameters b u k V ρ C q) (ht : 0 < t) (ht' : t ≤ b.tm)
    (hz : 0 ≤ z) (hr : r^2 = z + (2*u+t)*t) :
    first b t z ≤ partA u V t z r := by
  obtain ⟨_,_,hv,hv',_,hm,_⟩ := tile_facts h.tile
  have ht₁ := ht'.trans hm
  have hU := h.U
  have hu : 0 < u := by linarith only [hU.1]
  have hV := h.slope
  have hv₁ := hv.trans hV.1
  have hvl : 0 ≤ b.vl := by linarith only [hv]
  have hV₀ : 0 < V := by linarith only [hv₁]
  have hj : 0 ≤ j t z := add_nonneg hz (sq_nonneg _)
  have hy : 0 ≤ smallY t z := by unfold smallY; positivity
  have hr' : smallY t z ≤ r^2 := by
    rw [hr]
    unfold smallY
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by linarith only [hU.1]) ht.le)
  have h₁ : 198/100*((smallY t z)^2/24+(smallY t z)^3/720) ≤
      2*u*(cosh r-1-r^2/2) := by
    refine mul_le_mul (by linarith only [hU.1]) ?_ (by positivity) (by positivity)
    apply le_trans (b := (r^2)^2/24+(r^2)^3/720)
    · gcongr
    · linarith only [even_est r]
  have ha : 0 ≤ 1-(1+t)/2 := by linarith only [ht₁]
  have hb : 0 ≤ 3-t := by linarith only [ht₁]
  have hc : 0 ≤ 5-t := by linarith only [ht₁]
  have h₂ : b.vl*j t z*((1-(1+t)/2)*smallY t z +
      (3-t)*(smallY t z)^2/24+(5-t)*(smallY t z)^3/720) ≤
      V*j t z*(r*sinh r-(u+t)*(cosh r-1)) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_right hV.1 hj) ?_ (by positivity) (by positivity)
    refine le_trans ?_ (pair_est r (by linarith only [hU.2,ht₁] : u+t ≤ 2))
    have h₄ : 3-t ≤ 4-(u+t) := by linarith only [hU.2]
    have h₆ : 5-t ≤ 6-(u+t) := by linarith only [hU.2]
    exact add_le_add (add_le_add
      (mul_le_mul (by linarith only [hU.2]) hr' hy (by linarith only [hU.2,ht₁]))
      (div_le_div_of_nonneg_right (mul_le_mul h₄ (pow_le_pow_left₀ hy hr' 2)
        (by positivity) (hb.trans h₄)) (by norm_num)))
      (div_le_div_of_nonneg_right (mul_le_mul h₆ (pow_le_pow_left₀ hy hr' 3)
        (by positivity) (hc.trans h₆)) (by norm_num))
  have he := Real.add_one_le_exp t
  have h₃ : -(1001/1000)*j t z*t ≤ j t z*((V-1)*u*(exp t-1)-V*t) := by
    rw [mul_assoc, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hj
    have hv₂ : 0 ≤ V-1 := by linarith only [hv₁]
    have hg := mul_le_mul_of_nonneg_left (show t ≤ exp t-1 by linarith only [he])
      (show 0 ≤ (V-1)*u by positivity)
    have hc' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU.1 hv₂) ht.le
    linarith only [hg,hc',mul_le_mul_of_nonneg_right (hV.2.trans hv') ht.le]
  have h₄ : 2*u*(exp t-1-t) ≤ 2*(t^2/2+t^3/6+t^4/19) :=
    mul_le_mul (by linarith only [hU.2]) (exp_est ht.le ht₁).2.2 (by linarith only [he])
      (by norm_num)
  have h₅ : 0 ≤ 2*u*(1-u)*t*(exp t-1) := by
    have : 0 ≤ 1-u := sub_nonneg.mpr hU.2
    have : 0 ≤ exp t-1 := by linarith only [he,ht]
    positivity
  have key : partA u V t z r =
      2*u*(cosh r-1-r^2/2) + V*j t z*(r*sinh r-(u+t)*(cosh r-1)) +
      j t z*((V-1)*u*(exp t-1)-V*t) - 2*u*(exp t-1-t) + 2*u*(1-u)*t*(exp t-1) := by
    unfold partA j
    rw [hr]
    ring
  rw [key]
  dsimp only [first]
  linarith only [h₁,h₂,h₃,h₄,h₅]

lemma lower_B (h : Parameters b u k V ρ C q) (ht : 0 < t) (ht' : t ≤ b.tm)
    (hz : z ∈ Icc (0:ℝ) 1) : second b t z ≤ partB u k V ρ t z := by
  obtain ⟨hkl,hkh,hvl,_,hrl,hm,_⟩ := tile_facts h.tile
  have ht₁ := ht'.trans hm
  have hu := h.U
  have hk := h.K
  have hV := h.slope
  have hρ := h.weight
  have hu₀ : 0 < u := by linarith only [hu.1]
  have hk₀ := hkl.trans_le hk.1
  have hρ₀ := hrl.trans_le hρ.1
  have hV₀ : 0 < V := by linarith only [hV.1,hvl]
  have hh : 0 < b.kh := hk₀.trans_le hk.2
  have hz₀ := hz.1
  have hj : 0 ≤ j t z := add_nonneg hz.1 (sq_nonneg _)
  have hkz : b.kh*z ≤ 1 := (mul_le_of_le_one_right hh.le hz.2).trans hkh
  have hp : 0 ≤ 1-b.kh*z/3 := by linarith only [hkz]
  have hlo : 0 ≤ lowExp t := by unfold lowExp; positivity
  have hhi : 0 ≤ highExp t := by unfold highExp; positivity
  obtain ⟨he₁,he₂,_⟩ := exp_est ht.le ht₁
  obtain ⟨hl,hh'⟩ := exp_minus_est (mul_nonneg hk₀.le hz.1)
  have ha : 198/100*t^2+99/100*b.kl*z^2*(1-b.kh*z/3) ≤
      2*u*((exp (-(k*z))-1)/k+j t z) := by
    have hc : 198/100*t^2+99/100*b.kl*z^2*(1-b.kh*z/3) ≤
        2*u*t^2+u*k*z^2*(1-k*z/3) := by
      gcongr
      · linarith only [hu.1]
      · exact hu.1
      · exact hk.1
      · exact hk.2
    apply hc.trans
    have he : -z+k*z^2/2-k^2*z^3/6 ≤ (exp (-(k*z))-1)/k := by
      apply (le_div_iff₀ hk₀).mpr
      linarith only [hl]
    unfold j
    linarith only [mul_le_mul_of_nonneg_left he hu₀.le]
  have hpos := mul_le_mul (mul_le_mul hρ.1 he₁ hlo hρ₀.le) ha (by positivity)
    (mul_nonneg hρ₀.le (Real.exp_pos _).le)
  have hb : u^2*(1-exp (-(k*z)))+z*exp (-(k*z)) ≤
      z*(b.kh+1-b.kl*z+b.kh^2*z^2/2) := by
    have ha' : u^2*(1-exp (-(k*z))) ≤ b.kh*z := by
      have hle : 1-exp (-(k*z)) ≤ k*z := by linarith only [Real.add_one_le_exp (-(k*z))]
      refine (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans ?_
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hu₀.le hu.2)).trans
        (mul_le_mul_of_nonneg_right hk.2 hz.1)
    have he : exp (-(k*z)) ≤ 1-b.kl*z+b.kh^2*z^2/2 := by
      apply hh'.trans
      rw [mul_pow]
      gcongr <;> first | exact hk.1 | exact hk.2
    linarith only [ha',mul_le_mul_of_nonneg_left he hz.1]
  have hx : 0 ≤ u^2*(1-exp (-(k*z)))+z*exp (-(k*z)) := by
    have : 0 ≤ 1-exp (-(k*z)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hk₀.le hz.1)))
    positivity
  have hneg := mul_le_mul
    (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul hρ.2 hV.2 hV₀.le (hρ₀.le.trans hρ.2)) he₂
        (Real.exp_pos _).le (by have := hρ₀.trans_le hρ.2; have := hV₀.trans_le hV.2; positivity))
      hj)
    hb hx (by have := hρ₀.trans_le hρ.2; have := hV₀.trans_le hV.2; positivity)
  unfold second partB
  linarith only [hpos,hneg]

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N10
