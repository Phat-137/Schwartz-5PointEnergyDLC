import FivePointMonotone.TaskStatements.PhaseDiagram.Phases

namespace FivePointMonotone.Solutions.PhaseDiagram.N

open FivePointMonotone.Foundation FivePointMonotone.PhaseDiagram.Phases
open Set

variable {n : ℕ}

private lemma quadratic_exp (x : ℝ) (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  simpa using Real.pow_div_factorial_le_exp x hx 2

/-- A single quadratic term at r / 16 suffices for both scale bounds. -/
private lemma base_bounds (s : Scales n) :
    s.r ^ 16 < base s ∧ Real.log s.r + 4 < s.r / 8 := by
  have hr := s.rLarge
  have hr₀ : 0 < s.r := by linarith
  have h : s.r < Real.exp (s.r / 16) := by
    apply lt_of_lt_of_le _ (quadratic_exp _ (by positivity : 0 ≤ s.r / 16))
    nlinarith [mul_pos hr₀ (show 0 < s.r - 512 by linarith)]
  constructor
  · calc
      s.r ^ 16 < Real.exp (s.r / 16) ^ 16 := pow_lt_pow_left₀ h hr₀.le (by decide)
      _ = base s := by rw [← Real.exp_nat_mul]; unfold base; congr 1; norm_num; ring
  · linarith [(Real.log_lt_iff_lt_exp hr₀).mpr h]

private lemma small_power (s : Scales n) (j : ℕ) (hj : j < 16) :
    100 * s.r ^ j < base s := by
  have hr : 1 ≤ s.r := by linarith [s.rLarge]
  calc
    100 * s.r ^ j ≤ s.r * s.r ^ j :=
      mul_le_mul_of_nonneg_right (by linarith [s.rLarge]) (by positivity)
    _ = s.r ^ (j + 1) := (pow_succ' _ _).symm
    _ ≤ s.r ^ 16 := pow_le_pow_right₀ hr hj
    _ < base s := (base_bounds s).1

private lemma base_large (s : Scales n) : 100 * s.r < base s := by
  simpa using small_power s 1 (by decide)

private lemma base_four (s : Scales n) : 4 ≤ base s := by
  linarith [base_large s, s.rLarge]

private lemma base_one (s : Scales n) : 1 < base s := by
  linarith [base_four s]

private lemma base_pos (s : Scales n) : 0 < base s := Real.exp_pos _

private lemma error_bounds (s : Scales n) :
    0 < lowerError s ∧ lowerError s < upperError s ∧ upperError s < 1 / 100 ∧
    0 < slopeError s ∧ slopeError s < upperError s ∧ 2 * s.r ^ 4 < Real.sqrt (base s) := by
  have hr : 1 < s.r := by linarith [s.rLarge]
  have hR := base_pos s
  have hδ : slopeError s < upperError s :=
    div_lt_div_of_pos_right (pow_lt_pow_right₀ hr (by decide : 3 < 4)) hR
  refine ⟨?_, lt_trans ?_ hδ, ?_, ?_, hδ, ?_⟩
  · unfold lowerError
    positivity
  · exact div_lt_div_of_pos_left (by positivity) hR (by
      simpa using pow_lt_pow_right₀ (base_one s) (by decide : 1 < 2))
  · apply (div_lt_div_iff₀ hR (by norm_num : (0 : ℝ) < 100)).mpr
    linarith only [small_power s 4 (by decide)]
  · unfold slopeError
    positivity
  · apply Real.lt_sqrt_of_sq_lt
    calc
      (2 * s.r ^ 4) ^ 2 = 4 * s.r ^ 8 := by ring
      _ ≤ 100 * s.r ^ 8 := by gcongr; norm_num
      _ < base s := small_power s 8 (by decide)

private lemma coefficient_bounds {c : Weights n} (hc : c ∈ weightBox n) (i : Index n) :
    0 ≤ coefficient c i ∧ coefficient c i ≤ 2 := by
  unfold coefficient
  split
  · rename_i hi
    obtain ⟨hl, hu⟩ := hc ⟨i.val - 1, by omega⟩
    constructor <;> linarith
  · norm_num

private lemma weight_bounds (s : Scales n) {c : Weights n} (hc : c ∈ weightBox n) :
    1 ≤ totalWeight c ∧ totalWeight c ≤ s.r := by
  have hl : 0 ≤ ∑ i, coefficient c i :=
    Finset.sum_nonneg fun i _ => (coefficient_bounds hc i).1
  have hu := Finset.sum_le_card_nsmul Finset.univ (coefficient c) 2
    (fun i _ => (coefficient_bounds hc i).2)
  simp only [Finset.card_univ, Index, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hu
  unfold totalWeight
  push_cast
  constructor <;> linarith [s.rCount, Nat.cast_nonneg (α := ℝ) n]

/-- Keep the integer power separate from its factor in [1/2, 2]. -/
private def MatchedAt (s : Scales n) (l : ℝ) (k : ℕ) : Prop :=
  (∃ i, l = low s i ∧ k = 4 * (i.val + 1)) ∨
  (∃ i, l = high s i ∧ k = 8 * (n + 1) + 4 - 4 * (i.val + 1) + 1)

private lemma matched_of_ne {s : Scales n} {l : ℝ} (hl : HasExponent s l)
    (hne : l ≠ bigExponent s) : ∃ k, MatchedAt s l k := by
  rcases hl with h | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact (hne h).elim
  · exact ⟨_, Or.inl ⟨i, rfl, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨i, rfl, rfl⟩⟩

private lemma matched_bounds {s : Scales n} {l : ℝ} {k : ℕ} (hl : MatchedAt s l k) :
    4 ≤ k ∧ k + 3 ≤ 8 * (n + 1) + 4 ∧ base s ^ k / 2 ≤ l ∧ l ≤ 2 * base s ^ k := by
  have bounds (a : ℝ) (ha : a ∈ Icc (1 / 2) 2) (j : ℕ) :
      base s ^ j / 2 ≤ a * base s ^ j ∧ a * base s ^ j ≤ 2 * base s ^ j := by
    have hR := (pow_pos (base_pos s) j).le
    refine ⟨?_, mul_le_mul_of_nonneg_right ha.2 hR⟩
    calc
      base s ^ j / 2 = 1 / 2 * base s ^ j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha.1 hR
  rcases hl with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
  · exact ⟨by omega, by omega, bounds _ (s.alpha_mem i) _⟩
  · exact ⟨by omega, by omega, bounds _ (s.beta_mem i) _⟩

private lemma matched_gap {s : Scales n} {l m : ℝ} {u v : ℕ}
    (hl : MatchedAt s l u) (hm : MatchedAt s m v) (hne : l ≠ m) :
    u + 4 ≤ v ∨ v + 4 ≤ u := by
  rcases hl with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;>
    rcases hm with ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
  · have hij : i.val ≠ j.val := fun h => hne (congrArg (low s) (Fin.ext h))
    omega
  · omega
  · omega
  · have hij : i.val ≠ j.val := fun h => hne (congrArg (high s) (Fin.ext h))
    omega

private lemma shift_power {s : Scales n} {l : ℝ} {u v d : ℕ}
    (hl : MatchedAt s l u) (h : u + d ≤ v) :
    l * base s ^ d ≤ 2 * base s ^ v := by
  calc
    l * base s ^ d ≤ 2 * base s ^ u * base s ^ d :=
      mul_le_mul_of_nonneg_right (matched_bounds hl).2.2.2 (pow_pos (base_pos s) _).le
    _ = 2 * base s ^ (u + d) := by rw [mul_assoc, pow_add]
    _ ≤ 2 * base s ^ v := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (base_one s).le h) (by norm_num)

private lemma matched_ratio {s : Scales n} {l m : ℝ} {u v d : ℕ}
    (hl : MatchedAt s l u) (hm : MatchedAt s m v) (h : u + d ≤ v) :
    l * base s ^ d ≤ 4 * m := by
  apply (shift_power hl h).trans
  linarith only [(matched_bounds hm).2.2.1]

private lemma four_le_power (s : Scales n) {k : ℕ} (hk : k ≠ 0) : 4 ≤ base s ^ k :=
  (base_four s).trans (le_self_pow₀ (base_one s).le hk)

private lemma exponent_bounds {s : Scales n} {l : ℝ} (hl : HasExponent s l) :
    base s ^ 4 / 2 ≤ l ∧ l ≤ bigExponent s ∧
    (l ≠ bigExponent s → l * base s ^ 3 ≤ 2 * bigExponent s) := by
  by_cases hb : l = bigExponent s
  · subst l
    refine ⟨?_, le_rfl, fun h => (h rfl).elim⟩
    have h : base s ^ 4 ≤ bigExponent s :=
      pow_le_pow_right₀ (base_one s).le (by omega : 4 ≤ 8 * (n + 1) + 4)
    linarith only [h, four_le_power s (by decide : 4 ≠ 0)]
  obtain ⟨k, hk⟩ := matched_of_ne hl hb
  obtain ⟨hk₁, hk₂, hk₃, _⟩ := matched_bounds hk
  have hlow : base s ^ 4 / 2 ≤ l :=
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (base_one s).le hk₁) (by norm_num)).trans hk₃
  have hupper : l * base s ^ 3 ≤ 2 * bigExponent s := shift_power hk hk₂
  refine ⟨hlow, ?_, fun _ => hupper⟩
  have hpos : 0 ≤ l := (div_nonneg (pow_pos (base_pos s) _).le (by norm_num)).trans hlow
  have htwo : 2 ≤ base s ^ 3 := le_trans (by norm_num) (four_le_power s (by decide))
  linarith only [mul_le_mul_of_nonneg_left htwo hpos, hupper]

private lemma exponent_pos {s : Scales n} {l : ℝ} (hl : HasExponent s l) : 0 < l :=
  lt_of_lt_of_le (div_pos (pow_pos (base_pos s) _) (by norm_num)) (exponent_bounds hl).1

private lemma smaller_matched {s : Scales n} {l m : ℝ}
    (hl : HasExponent s l) (hm : HasExponent s m) (hb : m ≠ bigExponent s) (hlt : l < m) :
    l * base s ^ 4 ≤ 4 * m := by
  obtain ⟨u, hu⟩ := matched_of_ne hl (hlt.trans_le (exponent_bounds hm).2.1).ne
  obtain ⟨v, hv⟩ := matched_of_ne hm hb
  rcases matched_gap hu hv hlt.ne with h | h
  · exact matched_ratio hu hv h
  · have hrev := matched_ratio hv hu h
    have hmul := mul_le_mul_of_nonneg_left (four_le_power s (by decide : 4 ≠ 0))
      (exponent_pos hm).le
    linarith only [hrev, hmul, hlt]

private lemma larger_ratio {s : Scales n} {l m : ℝ}
    (hl : HasExponent s l) (hm : HasExponent s m) (hlt : m < l) :
    base s ^ 3 / 4 ≤ l / m := by
  apply (div_le_div_iff₀ (by norm_num) (exponent_pos hm)).mpr
  rw [mul_comm, mul_comm l]
  by_cases hb : l = bigExponent s
  · subst l
    have h := (exponent_bounds hm).2.2 hlt.ne
    linarith only [h, exponent_pos hl]
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (base_one s).le
      (by decide : 3 ≤ 4)) (exponent_pos hm).le).trans (smaller_matched hm hl hb hlt)

private lemma high_low_ratio (s : Scales n) (i j : Index n) :
    base s ^ 5 / 4 ≤ high s j / low s i := by
  have hl : HasExponent s (low s i) := Or.inr (Or.inl ⟨i, rfl⟩)
  apply (div_le_div_iff₀ (by norm_num) (exponent_pos hl)).mpr
  rw [mul_comm, mul_comm (high s j)]
  have hi : MatchedAt s (low s i) (4 * (i.val + 1)) := Or.inl ⟨i, rfl, rfl⟩
  have hj : MatchedAt s (high s j) (8 * (n + 1) + 4 - 4 * (j.val + 1) + 1) :=
    Or.inr ⟨j, rfl, rfl⟩
  exact matched_ratio hi hj (by omega)

private lemma product_identity (s : Scales n) (i : Index n) :
    low s i * high s i = s.alpha i * s.beta i * (bigExponent s * base s) := by
  unfold low high baseLow baseHigh bigExponent
  rw [mul_mul_mul_comm, ← pow_add, ← pow_succ]
  congr 2
  omega

/-- Both tails follow by absorbing the prefactor into exp(t / 4). -/
private lemma exp_decay (s : Scales n) (t y : ℝ) (ht : 16 * s.r ≤ t) (hy : t / 2 ≤ y) :
    Real.exp (-y) ≤ 1 / base s ^ 2 ∧ t * Real.exp (-y) ≤ 1 / base s ^ 4 := by
  have ht₀ : 32 ≤ t := by linarith [s.rLarge]
  have ht₁ : 0 < t := by linarith
  have hfactor : t ≤ Real.exp (t / 4) := by
    apply le_trans _ (quadratic_exp _ (by positivity : 0 ≤ t / 4))
    nlinarith only [mul_le_mul_of_nonneg_right ht₀ ht₁.le]
  have htail : t * Real.exp (-y) ≤ 1 / base s ^ 4 := by
    calc
      t * Real.exp (-y) ≤ Real.exp (t / 4) * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le
      _ = Real.exp (t / 4 + -y) := (Real.exp_add _ _).symm
      _ ≤ 1 / base s ^ 4 := by
        unfold base
        rw [one_div, ← Real.exp_nat_mul, ← Real.exp_neg, Real.exp_le_exp]
        norm_num
        linarith only [ht, hy]
  refine ⟨?_, htail⟩
  calc
    Real.exp (-y) ≤ t * Real.exp (-y) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)
    _ ≤ 1 / base s ^ 4 := htail
    _ ≤ 1 / base s ^ 2 := div_le_div_of_nonneg_left zero_le_one (pow_pos (base_pos s) _)
      (pow_le_pow_right₀ (base_one s).le (by decide))

private lemma exponent_decay {s : Scales n} {l : ℝ} (hl : HasExponent s l) :
    Real.exp (-l / 2) ≤ 1 / base s ^ 2 ∧ l * Real.exp (-l / 2) ≤ 1 / base s ^ 4 := by
  have ht : 16 * s.r ≤ l := by
    have hR := le_self_pow₀ (base_one s).le (by decide : 4 ≠ 0)
    linarith only [hR, s.rLarge, base_large s, (exponent_bounds hl).1]
  rw [neg_div]
  exact exp_decay s l (l / 2) ht le_rfl

private lemma ratio_decay (s : Scales n) (t x : ℝ) (ht : base s ^ 3 / 4 ≤ t)
    (hx : s.r / 2 ≤ x) :
    Real.exp (-(t * x)) ≤ 1 / base s ^ 2 ∧ t * Real.exp (-(t * x)) ≤ 1 / base s ^ 4 := by
  have ht' : 16 * s.r ≤ t := by
    have hR := le_self_pow₀ (base_one s).le (by decide : 3 ≠ 0)
    linarith only [ht, hR, s.rLarge, base_large s]
  apply exp_decay s t (t * x) ht'
  have ht₀ : 0 ≤ t := by linarith [s.rLarge]
  have hx' : 1 / 2 ≤ x := by linarith [s.rLarge]
  linarith only [mul_le_mul_of_nonneg_left hx' ht₀]

private lemma mixture_lower (s : Scales n) {c : Weights n} (hc : c ∈ weightBox n) (t : ℝ) :
    Real.exp (bigExponent s * t) ≤ mixture s c t := by
  unfold mixture
  apply le_trans _ (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg (coefficient_bounds hc i).1 (Real.exp_pos _).le))
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

private lemma low_energy (s : Scales n) {c : Weights n} (hc : c ∈ weightBox n)
    (p : DepthPair) (hp : p ∈ depthSet) (he : energyAt s c p ≤ 10 * totalWeight c) :
    bigExponent s * (p.1 * p.2) ≤ s.r ∧
    p.1 ≤ Real.sqrt s.r / base s ^ (4 * (n + 1) + 2) := by
  have hpos (t : ℝ) : 0 ≤ mixture s c t :=
    (Real.exp_pos _).le.trans (mixture_lower s hc t)
  have hcross : 4 * Real.exp (bigExponent s * (p.1 * p.2)) ≤ energyAt s c p := by
    unfold energyAt familyEnergy depthEnergy
    linarith only [mixture_lower s hc (p.1 * p.2), hpos (-p.1), hpos (-p.2),
      hpos (2 * p.1 ^ 2 - 1), hpos (2 * p.2 ^ 2 - 1)]
  have hprod : bigExponent s * (p.1 * p.2) ≤ s.r := by
    apply Real.exp_le_exp.mp
    change Real.exp _ ≤ base s
    linarith only [hcross, he, (weight_bounds s hc).2, base_large s, s.rLarge]
  refine ⟨hprod, (le_div_iff₀ (pow_pos (base_pos s) _)).mpr ?_⟩
  apply Real.le_sqrt_of_sq_le
  calc
    (p.1 * base s ^ (4 * (n + 1) + 2)) ^ 2 = bigExponent s * p.1 ^ 2 := by
      unfold bigExponent
      rw [mul_pow, ← pow_mul, mul_comm, show (4 * (n + 1) + 2) * 2 = 8 * (n + 1) + 4 by omega]
    _ ≤ bigExponent s * (p.1 * p.2) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp.2.1 hp.1)
        (pow_pos (base_pos s) _).le
    _ ≤ s.r := hprod

theorem n06 : n06Spec := by
  intro n s c hc
  obtain ⟨hpow, hlog⟩ := base_bounds s
  obtain ⟨hW₁, hW₂⟩ := weight_bounds s hc
  obtain ⟨hE, hED, hD, hδ, hδD, hroot⟩ := error_bounds s
  refine ⟨hpow, hlog, hW₁, hW₂, hE, hED, hD, hδ, hδD, hroot, product_identity s,
    ?_, ?_, fun _ _ => larger_ratio, high_low_ratio s, ratio_decay s, low_energy s hc⟩
  · intro l hl
    obtain ⟨hlow, hbig, hupper⟩ := exponent_bounds hl
    exact ⟨hlow, hbig, fun h => (le_div_iff₀ (pow_pos (base_pos s) _)).mpr (hupper h),
      exponent_decay hl⟩
  · intro l m hl hm hb hlt
    exact (div_le_div_iff₀ (exponent_pos hm) (pow_pos (base_pos s) _)).mpr
      (smaller_matched hl hm hb hlt)

end FivePointMonotone.Solutions.PhaseDiagram.N
