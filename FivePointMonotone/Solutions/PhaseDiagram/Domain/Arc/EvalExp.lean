import FivePointMonotone.Solutions.PhaseDiagram.Domain.Bounds

/-!
# Exponential enclosures for the Newton charts

At each endpoint evaluate the degree-six Taylor polynomial at x/1024
with a common integer denominator. Add a remainder of 10⁻¹⁸, then
square ten times. Monotonicity of exp gives the entire interval.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open Fixed

private def U : ℤ := 1024*S
private def den := 720*U^6
private def numerator (i : ℤ) : ℤ :=
  (720*U^6 + i*(720*U^5 + i*(360*U^4 + i*(120*U^3 + i*(30*U^2 + i*(6*U+i))))))*S
private def seed (i : ℤ) := numerator i / den

private def small (a : Box) : Box :=
  ⟨seed a.lo - 10^8, seed a.hi + 1 + 10^8, a.ok && decide (-8*S ≤ a.lo ∧ a.hi ≤ 8*S)⟩

private def squarePos (a : Box) : Box :=
  ⟨a.lo*a.lo/S, a.hi*a.hi/S+1, a.ok && decide (0 ≤ a.lo)⟩

private def amplify : ℕ → Box → Box
  | 0, a => a
  | n+1, a => squarePos (amplify n a)

def fastExp (a : Box) : Box := amplify 10 (small a)

private lemma floor_bounds (m d : ℤ) (hd : 0 < d) :
    (↑(m/d) : ℝ)*d ≤ m ∧ (m:ℝ) ≤ (↑(m/d + 1 : ℤ) : ℝ)*d := by
  constructor
  · rw [mul_comm]
    exact_mod_cast Int.mul_ediv_self_le (x := m) hd.ne'
  · rw [Int.cast_add,Int.cast_one]
    exact_mod_cast (Int.lt_ediv_add_one_mul_self m hd).le

private noncomputable def arg (i : ℤ) : ℝ := (i:ℝ) / U

private lemma poly_eq (i : ℤ) :
    (↑(numerator i) : ℝ) / den =
      (∑ k ∈ Finset.range 7, arg i ^ k / k.factorial)*S := by
  simp only [numerator, den, arg, Int.cast_add, Int.cast_mul, Int.cast_pow]
  norm_num [Finset.sum_range_succ, Nat.factorial]
  have hU : (U:ℝ) ≠ 0 := by norm_num [U,S]
  field_simp
  ring

private lemma point (i : ℤ) (hlo : -8*S ≤ i) (hhi : i ≤ 8*S) :
    (↑(seed i - 10^8 : ℤ) : ℝ) ≤ Real.exp (arg i)*S ∧
    Real.exp (arg i)*S ≤ (↑(seed i + 1 + 10^8 : ℤ) : ℝ) := by
  have hy : |arg i| ≤ 1/128 := by
    have hi : -(8:ℝ)*S ≤ i ∧ (i:ℝ) ≤ 8*S := by exact_mod_cast And.intro hlo hhi
    rw [abs_le, arg, le_div_iff₀ (show (0:ℝ) < U by norm_num [U,S]),
      div_le_iff₀ (show (0:ℝ) < U by norm_num [U,S])]
    simp only [U, Int.cast_mul, Int.cast_ofNat]
    constructor <;> linarith only [hi.1,hi.2]
  let p := ∑ k ∈ Finset.range 7, arg i ^ k / k.factorial
  have herr : |Real.exp (arg i) - p| * S ≤ 10^8 := by
    have hb := Real.exp_bound (hy.trans (by norm_num)) (n := 7) (by decide)
    refine (mul_le_mul_of_nonneg_right hb Holds.spos.le).trans ?_
    have hp := pow_le_pow_left₀ (abs_nonneg _) hy 7
    norm_num [Nat.factorial, S]
    linarith only [hp]
  rw [← abs_of_pos Holds.spos, ← abs_mul, sub_mul, abs_le] at herr
  have hd : (0:ℝ) < den := by norm_num [den,U,S]
  obtain ⟨h₁,h₂⟩ := floor_bounds (numerator i) den (by decide)
  rw [← le_div_iff₀ hd, poly_eq] at h₁
  rw [← div_le_iff₀ hd, poly_eq] at h₂
  change (seed i:ℝ) ≤ p*S at h₁
  change p*S ≤ (↑(seed i + 1 : ℤ):ℝ) at h₂
  rw [Int.cast_sub, Int.cast_add]
  norm_num only [Int.cast_pow, Int.cast_ofNat]
  constructor <;> linarith only [h₁,h₂,herr.1,herr.2]

variable {a : Box} {x : ℝ}

private lemma hold_small (ha : Holds a x) : Holds (small a) (Real.exp (x/1024)) := by
  intro h
  change (a.ok && decide (-8*S ≤ a.lo ∧ a.hi ≤ 8*S)) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have he := ha h.1
  have hh : a.lo ≤ a.hi := Int.cast_le.mp (he.1.trans he.2)
  have h₁ := point a.lo h.2.1 (hh.trans h.2.2)
  have h₂ := point a.hi (h.2.1.trans hh) h.2.2
  have hu : (0:ℝ) < U := by norm_num [U,S]
  have hb : arg a.lo ≤ x/1024 ∧ x/1024 ≤ arg a.hi := by
    rw [arg, arg, div_le_iff₀ hu, le_div_iff₀ hu]
    simp only [U,Int.cast_mul,Int.cast_ofNat]
    constructor <;> linarith only [he.1,he.2]
  exact ⟨h₁.1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb.1) Holds.spos.le),
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb.2) Holds.spos.le).trans h₂.2⟩

private lemma hold_square (ha : Holds a x) : Holds (squarePos a) (x*x) := by
  intro h
  change (a.ok && decide (0 ≤ a.lo)) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have he := ha h.1
  have hp : (0:ℝ) ≤ a.lo := by exact_mod_cast h.2
  have h₁ := mul_self_le_mul_self hp he.1
  have h₂ := mul_self_le_mul_self (hp.trans he.1) he.2
  have l := (floor_bounds (a.lo*a.lo) S (by decide)).1
  have r := (floor_bounds (a.hi*a.hi) S (by decide)).2
  rw [Int.cast_mul] at l r
  have heq : x*S*(x*S) = x*x*S*S := by ring
  rw [heq] at h₁ h₂
  exact ⟨le_of_mul_le_mul_right (l.trans h₁) Holds.spos,
    le_of_mul_le_mul_right (h₂.trans r) Holds.spos⟩

private lemma hold_amplify (ha : Holds a (Real.exp x)) (n : ℕ) :
    Holds (amplify n a) (Real.exp (2^n*x)) := by
  induction n with
  | zero => simpa [amplify]
  | succ n ih =>
    rw [show (2:ℝ)^(n+1)*x = 2^n*x+2^n*x by ring, Real.exp_add]
    exact hold_square ih

lemma hold_fastExp (ha : Holds a x) : Holds (fastExp a) (Real.exp x) := by
  have h := hold_amplify (hold_small ha) 10
  rwa [show (2:ℝ)^10*(x/1024) = x by ring] at h

end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
