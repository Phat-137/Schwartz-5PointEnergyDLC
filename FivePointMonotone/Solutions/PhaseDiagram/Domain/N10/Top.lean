import FivePointMonotone.Solutions.PhaseDiagram.Domain.N10.Pairs
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N10.Tail

/-!
# The last pair of exponentials

The two exponent changes are Z ± d. We keep only the linear part of
the energy and use a sixth-degree upper bound for the loss from the
exponent derivative. Averaging cancels the odd powers of the spread d.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N10
open Set Real
noncomputable section

def center (u k t r : ℝ) := 2*k*(2*u*t+t^2+r^2)
def spread (u k t r : ℝ) := 4*k*(u+t)*r
def linearTop (u k t r : ℝ) := 2*k*(2*u*t+r^2)+8*k^2*u^2*r^2
def pairTop (Z d : ℝ) := (exp (Z-d)+exp (Z+d))/2
def diffTop (q Z d : ℝ) :=
  ((Z-d-q)*exp (Z-d)+(Z+d-q)*exp (Z+d))/2 + q

def partC (u k V C q t z r : ℝ) :=
  let Z := center u k t r
  let d := spread u k t r
  C*exp t*(2*u*(pairTop Z d-1-linearTop u k t r) + V*j t z*diffTop q Z d)

variable {b : Tile} {u k V ρ C q t z r : ℝ}

private lemma center_bound (h : Parameters b u k V ρ C q) (ht : 0 < t)
    (hz : 0 ≤ z) (hr : r^2 = z + (2*u+t)*t) :
    center u k t r ≤ highZ b.kh t z ∧ spread u k t r ^ 2 ≤ highW b.kh t z := by
  have hk := (tile_facts h.tile).1.trans_le h.K.1
  have hu : 0 < u := by linarith only [h.U.1]
  have hk' := hk.trans_le h.K.2
  have hy : r^2 ≤ bigY t z := by
    rw [hr]
    unfold bigY
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith only [h.U.2]) ht.le)
  constructor
  · rw [show center u k t r = k*(4*(2*u+t)*t+2*z) by unfold center; rw [hr]; ring]
    unfold highZ
    gcongr <;> first | exact h.K.2 | linarith only [h.U.2]
  · rw [show spread u k t r^2 = 16*k^2*(u+t)^2*r^2 by unfold spread; ring]
    unfold highW
    gcongr <;> first | exact h.K.2 | exact h.U.2

private lemma tangent_top (hu : 0 < u) (hk : 0 < k) (ht : 0 < t) (r : ℝ) :
    0 ≤ pairTop (center u k t r) (spread u k t r) - 1 - linearTop u k t r := by
  let Z := center u k t r
  let d := spread u k t r
  have hZ : 0 ≤ Z := by unfold Z center; positivity
  have hd : 1+d^2/2 ≤ cosh d := by
    linarith only [even_est d, show 0 ≤ (d^2)^2 by positivity, show 0 ≤ (d^2)^3 by positivity]
  have pair : pairTop Z d = exp Z * cosh d := by
    rw [pairTop, cosh_eq, sub_eq_add_neg, exp_add, exp_add]
    ring
  have h : 1 + Z + d^2/2 ≤ pairTop Z d := by
    rw [pair]
    apply le_trans (b := (Z+1)*(1+d^2/2))
    · linarith only [mul_nonneg hZ (sq_nonneg d)]
    · exact mul_le_mul (Real.add_one_le_exp Z) hd (by positivity) (Real.exp_pos _).le
  have hw := mul_le_mul_of_nonneg_right (sq_le_sq₀ hu.le (by positivity : 0 ≤ u+t) |>.mpr
    (by linarith only [ht])) (show 0 ≤ k^2*r^2 by positivity)
  unfold Z d center spread at h
  unfold linearTop center spread
  linarith only [h,hw,show 0 ≤ k*t^2 by positivity]

private lemma loss_top (h : Parameters b u k V ρ C q) (ht : 0 < t)
    (hz : 0 ≤ z) (hr : r^2 = z + (2*u+t)*t)
    (hx : center u k t r - spread u k t r ∈ Icc (-(1/2)) b.X)
    (hy : center u k t r + spread u k t r ∈ Icc (-(1/2)) b.X) :
    -diffTop q (center u k t r) (spread u k t r) ≤
      (b.Q-1)*highZ b.kh t z + tail b.Q b.X*(highW b.kh t z + (highZ b.kh t z)^2) := by
  obtain ⟨hkl,_,_,_,_,_,hQ,hQ',hX⟩ := tile_facts h.tile
  have hu : 0 < u := by linarith only [h.U.1]
  have hk := hkl.trans_le h.K.1
  have hZ : 0 ≤ center u k t r := by unfold center; positivity
  have hT : 0 ≤ tail b.Q b.X := by
    rcases h.tile with h | h <;> rw [h] <;> norm_num [tail,loTile,hiTile]
  have h₁ := tail_exp h.Q.1 h.Q.2 hQ hQ' hx.1 hx.2 hX
  have h₂ := tail_exp h.Q.1 h.Q.2 hQ hQ' hy.1 hy.2 hX
  obtain ⟨hz',hw'⟩ := center_bound h ht hz hr
  refine le_trans (b := (q-1)*center u k t r + tail b.Q b.X*
    ((spread u k t r)^2+(center u k t r)^2)) ?_ ?_
  · unfold diffTop tail
    linarith only [h₁,h₂]
  · exact add_le_add (mul_le_mul (sub_le_sub h.Q.2 le_rfl) hz' hZ (by linarith only [hQ]))
      (mul_le_mul_of_nonneg_left (add_le_add hw' (pow_le_pow_left₀ hZ hz' _)) hT)

lemma lower_C (h : Parameters b u k V ρ C q) (ht : 0 < t) (ht' : t ≤ b.tm)
    (hz : 0 ≤ z) (hr : r^2 = z + (2*u+t)*t)
    (hx : center u k t r - spread u k t r ∈ Icc (-(1/2)) b.X)
    (hy : center u k t r + spread u k t r ∈ Icc (-(1/2)) b.X) :
    third b t z ≤ partC u k V C q t z r := by
  obtain ⟨hkl,_,hvl,_,_,hm,hQ,_⟩ := tile_facts h.tile
  have hu : 0 < u := by linarith only [h.U.1]
  have hk := hkl.trans_le h.K.1
  have hk' := hk.trans_le h.K.2
  have hV : 0 < V := by linarith only [hvl,h.slope.1]
  have hV' := hV.trans_le h.slope.2
  have hC := h.top.1
  have hC' := hC.trans h.top.2
  have hj : 0 ≤ j t z := add_nonneg hz (sq_nonneg _)
  have he := (exp_est ht.le (ht'.trans hm)).2.1
  have he' := (exp_pos t).le.trans he
  have hm' := loss_top h ht hz hr hx hy
  have hT : 0 ≤ tail b.Q b.X := by
    rcases h.tile with h | h <;> rw [h] <;> norm_num [tail,loTile,hiTile]
  have hq : 0 ≤ b.Q-1 := by linarith only [hQ]
  have hZ : 0 ≤ highZ b.kh t z := by unfold highZ; positivity
  have hW : 0 ≤ highW b.kh t z := by unfold highW bigY; positivity
  have ht₀ := mul_nonneg (show 0 ≤ C*exp t*(2*u) by positivity) (tangent_top hu hk ht r)
  have hh := mul_le_mul_of_nonneg_left hm' (show 0 ≤ V*exp t*j t z*C by positivity)
  have hc : V*exp t*j t z*C ≤ b.vh*highExp t*j t z*b.C := by
    gcongr <;> first | exact h.slope.2 | exact h.top.2
  have hl := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ (b.Q-1)*highZ b.kh t z+tail b.Q b.X*(highW b.kh t z+(highZ b.kh t z)^2)
      by positivity)
  dsimp only [third,partC]
  linarith only [ht₀,hh.trans hl]

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N10
