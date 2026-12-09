import FivePointMonotone.TaskStatements.PhaseDiagram.Domain

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone.PhaseDiagram.Domain

namespace N02

/-!
For an interval with ends L and R put t = (a - L) / (R - a). Clearing the
positive denominators gives a polynomial in t. Its coefficients are the
Bernstein coefficients up to positive binomial and scaling factors.
We use a slightly larger R in each case so that t is finite even at the
right endpoint in the statement.

The lists below store integer coefficients in increasing order. We compute
them directly from the five terms of the moment and evaluate by Horner's rule.
-/

private abbrev Coeffs := List ℤ

private def add : Coeffs → Coeffs → Coeffs
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

private def scale (a : ℤ) (p : Coeffs) : Coeffs := p.map (a * ·)

private def mul : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

private def power (p : Coeffs) : ℕ → Coeffs
  | 0 => [1]
  | n + 1 => mul p (power p n)

private def sub (p q : Coeffs) : Coeffs := add p (scale (-1) q)

private noncomputable def ev (t : ℝ) : Coeffs → ℝ
  | [] => 0
  | a :: p => a + t * ev t p

private theorem ev_add (t : ℝ) (p q : Coeffs) : ev t (add p q) = ev t p + ev t q := by
  induction p generalizing q with
  | nil => simp [add, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [add, ev]
    | cons b q => simp [add, ev, ih]; ring

private theorem ev_scale (t : ℝ) (a : ℤ) (p : Coeffs) : ev t (scale a p) = a * ev t p := by
  induction p with
  | nil => simp [scale, ev]
  | cons b p ih =>
    simp only [scale, List.map_cons, ev, Int.cast_mul] at ih ⊢
    rw [ih]
    ring

private theorem ev_mul (t : ℝ) (p q : Coeffs) : ev t (mul p q) = ev t p * ev t q := by
  induction p with
  | nil => simp [mul, ev]
  | cons a p ih => simp [mul, ev, ev_add, ev_scale, ih]; ring

private theorem ev_power (t : ℝ) (p : Coeffs) (n : ℕ) : ev t (power p n) = ev t p ^ n := by
  induction n with
  | zero => simp [power, ev]
  | succ n ih => rw [power, ev_mul, ih, pow_succ']

private theorem ev_sub (t : ℝ) (p q : Coeffs) : ev t (sub p q) = ev t p - ev t q := by
  simp [sub, ev_add, ev_scale, sub_eq_add_neg]

/-- A positive constant term suffices at t = 0. -/
private def positive : Coeffs → Bool
  | [] => false
  | a :: p => decide (0 < a) && p.all fun b => decide (0 ≤ b)

private theorem ev_nonneg {t : ℝ} (ht : 0 ≤ t) (p : Coeffs) (h : ∀ a ∈ p, 0 ≤ a) :
    0 ≤ ev t p := by
  induction p with
  | nil => simp [ev]
  | cons a p ih =>
    simp only [List.forall_mem_cons] at h
    exact add_nonneg (Int.cast_nonneg h.1) (mul_nonneg ht (ih h.2))

private theorem ev_pos {t : ℝ} (ht : 0 ≤ t) {p : Coeffs} (h : positive p = true) :
    0 < ev t p := by
  cases p with
  | nil => simp [positive] at h
  | cons a p =>
    simp [positive] at h
    exact add_pos_of_pos_of_nonneg (Int.cast_pos.mpr h.1) (mul_nonneg ht (ev_nonneg ht p h.2))

/-- The two depths have a common denominator, with a = x/d and b = y/d. -/
private structure Chart where
  d : Coeffs
  x : Coeffs
  y : Coeffs

private def Chart.swap (c : Chart) : Chart := ⟨c.d, c.y, c.x⟩
private def Chart.base (c : Chart) : Coeffs := power c.d 2

/-- Numerator of the nth moment with denominator (d²)ⁿ. -/
private def Chart.moment (c : Chart) (n : ℕ) : Coeffs :=
  let u := mul c.d (sub c.d c.x)
  let v := mul c.d (sub c.d c.y)
  let w := add c.base (mul c.x c.y)
  let r := scale 2 (power c.x 2)
  let s := scale 2 (power c.y 2)
  add (scale 2 (add (power u n) (power v n)))
    (add (scale 4 (power w n)) (add (power r n) (power s n)))

/-- Multiply 2b(1+ab)⁵ - (1-a)⁵ by d¹¹. Exchanging x and y gives the other test. -/
private def Chart.grad (c : Chart) : Coeffs :=
  sub (scale 2 (mul c.y (power (add c.base (mul c.x c.y)) 5)))
      (mul (power c.d 6) (power (sub c.d c.x) 5))

/-- The reference point (0, 1/2) in the same coordinates. -/
private def ref : Chart := ⟨[2], [0], [1]⟩

/-- Clear both denominators in the test Mₙ(a, b) - Mₙ(0,1/2) > m/1000. -/
private def Chart.shift (c : Chart) (n : ℕ) (m : ℤ) : Coeffs :=
  sub (scale 1000 (mul (c.moment n) (power ref.base n)))
      (mul (power c.base n) (add (scale 1000 (ref.moment n)) (scale m (power ref.base n))))

/-- Compare consecutive moments with the common denominator (d²)ⁿ⁺¹. -/
private def Chart.jump (c : Chart) (n : ℕ) : Coeffs :=
  sub (c.moment (n + 1)) (mul (c.moment n) c.base)

private structure Rep (c : Chart) (t a b : ℝ) : Prop where
  ht : 0 ≤ t
  hd : 0 < ev t c.d
  hx : ev t c.x = a * ev t c.d
  hy : ev t c.y = b * ev t c.d

variable {c : Chart} {t a b : ℝ}

private theorem Rep.swap (h : Rep c t a b) : Rep c.swap t b a :=
  ⟨h.ht, h.hd, h.hy, h.hx⟩

private theorem Rep.base_pos (h : Rep c t a b) : 0 < ev t c.base := by
  rw [Chart.base, ev_power]
  exact pow_pos h.hd _

private theorem Rep.moment (h : Rep c t a b) (n : ℕ) :
    ev t (c.moment n) = momentAt n (a, b) * (ev t c.base)^n := by
  simp only [Chart.moment, Chart.base, ev_add, ev_scale, ev_mul, ev_power, ev_sub, h.hx, h.hy,
    momentAt, familyEnergy, Foundation.depthEnergy, Int.cast_ofNat]
  generalize ev t c.d = d
  rw [show d * (d - a * d) = (1 + -a) * d^2 by ring,
      show d * (d - b * d) = (1 + -b) * d^2 by ring,
      show d^2 + a * d * (b * d) = (1 + a * b) * d^2 by ring,
      show 2 * (a * d)^2 = (1 + (2 * a^2 - 1)) * d^2 by ring,
      show 2 * (b * d)^2 = (1 + (2 * b^2 - 1)) * d^2 by ring]
  simp only [mul_pow]
  ring

private theorem Rep.grad (h : Rep c t a b) (ok : positive c.grad = true) :
    (1 - a)^5 < 2 * b * (1 + a * b)^5 := by
  have hp := ev_pos h.ht ok
  simp only [Chart.grad, Chart.base, ev_sub, ev_scale, ev_mul, ev_power, ev_add,
    h.hx, h.hy, Int.cast_ofNat] at hp
  apply (mul_lt_mul_iff_of_pos_right (pow_pos h.hd 11)).mp
  apply sub_pos.mp
  convert hp using 1
  ring

private theorem Rep.shift (h : Rep c t a b) (n : ℕ) (m : ℤ)
    (ok : positive (c.shift n m) = true) : (m : ℝ) / 1000 < shiftedMoment n (a, b) := by
  have hq : Rep ref t 0 (1 / 2) := by
    refine ⟨h.ht, ?_, ?_, ?_⟩ <;> norm_num [ref, ev]
  have hp := ev_pos h.ht ok
  simp only [Chart.shift, ev_sub, ev_scale, ev_mul, ev_add, ev_power, h.moment,
    hq.moment, Int.cast_ofNat] at hp
  have hf := mul_pos (mul_pos (show (0 : ℝ) < 1000 by norm_num) (pow_pos h.base_pos n))
    (pow_pos hq.base_pos n)
  apply (mul_lt_mul_iff_of_pos_right hf).mp
  apply sub_pos.mp
  rw [shiftedMoment, endpoint]
  convert hp using 1
  ring

private theorem Rep.jump (h : Rep c t a b) (n : ℕ) (ok : positive (c.jump n) = true) :
    momentAt n (a, b) < momentAt (n + 1) (a, b) := by
  have hp := ev_pos h.ht ok
  rw [Chart.jump, ev_sub, ev_mul, h.moment, h.moment, pow_succ, mul_assoc] at hp
  exact (mul_lt_mul_iff_of_pos_right (pow_pos h.base_pos (n + 1))).mp (by
    rw [pow_succ]
    exact sub_pos.mp hp)

/-- On the line take a = (1509 + 1870t) / (10000(1+t)) and b = 3739 / 10000 - a. -/
private def line : Chart := ⟨[10000, 10000], [1509, 1870], [2230, 1869]⟩

private theorem line_rep {a : ℝ} (ha : a ∈ Set.Icc (1509 / 10000) (3739 / 20000)) :
    ∃ t, Rep line t a (3739 / 10000 - a) := by
  obtain ⟨hl, hr⟩ := ha
  let t := (10000 * a - 1509) / (1870 - 10000 * a)
  have hd : 0 < 1870 - 10000 * a := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have he : t * (1870 - 10000 * a) = 10000 * a - 1509 := div_mul_cancel₀ _ hd.ne'
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · norm_num [line, ev]
    positivity
  · norm_num [line, ev]
    linarith only [he]
  · norm_num [line, ev]
    linarith only [he]

/-- On the hyperbola take a = u/(1000v) and b = 33v/u, with v = 1+t. -/
private def hyp : Chart :=
  let u := [66, 152]
  let v := [1, 1]
  ⟨scale 1000 (mul u v), power u 2, scale 33000 (power v 2)⟩

private theorem hyp_rep {a : ℝ} (ha : a ∈ Set.Icc (66 / 1000) (151 / 1000)) :
    ∃ t, Rep hyp t a ((33 / 1000) / a) := by
  obtain ⟨hl, hr⟩ := ha
  have ha' : 0 < a := by linarith
  let t := (1000 * a - 66) / (152 - 1000 * a)
  have hd : 0 < 152 - 1000 * a := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have he : t * (152 - 1000 * a) = 1000 * a - 66 := div_mul_cancel₀ _ hd.ne'
  have hu : 66 + t * 152 = a * (1000 * (1 + t)) := by linarith only [he]
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · norm_num [hyp, ev_scale, ev_power, ev_mul, ev]
    positivity
  · norm_num [hyp, ev_scale, ev_power, ev_mul, ev]
    rw [hu]
    ring
  · norm_num [hyp, ev_scale, ev_power, ev_mul, ev]
    rw [hu]
    field_simp
    ring

end N02

open N02

theorem n02 : n02Spec := by
  constructor
  · intro a ha
    obtain ⟨t, h⟩ := line_rep ha
    refine ⟨h.grad (by decide +kernel), ?_, ?_, ?_, ?_, h.jump 8 (by decide +kernel)⟩
    · simpa only [mul_comm a, z] using h.swap.grad (by decide +kernel)
    · simpa only [Int.cast_ofNat] using h.shift 6 20 (by decide +kernel)
    · simpa only [Int.cast_neg, Int.cast_ofNat, neg_div] using h.shift 7 (-3) (by decide +kernel)
    · simpa only [Int.cast_ofNat] using h.shift 8 6 (by decide +kernel)
  · intro a ha
    obtain ⟨t, h⟩ := hyp_rep ha
    refine ⟨?_, ?_, ?_, ?_, ?_, h.jump 9 (by decide +kernel)⟩
    · have ha' : 0 < a := by linarith [ha.1]
      simpa only [div_mul_cancel₀ _ ha'.ne'] using h.swap.grad (by decide +kernel)
    · simpa only [Int.cast_ofNat] using h.shift 6 17 (by decide +kernel)
    · simpa only [Int.cast_neg, Int.cast_ofNat, neg_div] using h.shift 7 (-12) (by decide +kernel)
    · simpa only [Int.cast_neg, Int.cast_ofNat, neg_div] using h.shift 8 (-9) (by decide +kernel)
    · simpa only [Int.cast_ofNat] using h.shift 9 26 (by decide +kernel)

end FivePointMonotone.Solutions.PhaseDiagram.Domain
