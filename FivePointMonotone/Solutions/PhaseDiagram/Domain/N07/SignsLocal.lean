import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.SignsCheck

/-!
# Local coefficient signs from the rational checks

Two free coefficients at the ends of a negative block still allow at
most two sign changes. The verified tail supplies every order from the
chosen cutoff onwards.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
open FivePointMonotone.PhaseDiagram.Domain Fixed Set
noncomputable section

private lemma sign_changes {first last : ℕ} (hf : first ≤ last) (f : ℕ → ℝ) (h0 : f 0 = 0)
    (hs : ∀ n, 1 ≤ n → n ≠ first → n ≠ last →
      if first < n ∧ n < last then f n < 0 else 0 < f n) :
    ¬ MoreThanSignChanges f 2 := by
  have neg (i : ℕ) (hi : f i < 0) : first ≤ i ∧ i ≤ last := by
    have hi₀ : i ≠ 0 := by rintro rfl; exact hi.ne h0
    by_contra! hc
    have h := hs i (by omega) (by omega) (by omega)
    rw [ite_eq_right (by omega)] at h
    exact hi.asymm h
  have impossible (i j k : ℕ) (hij : i < j) (hjk : j < k)
      (hi : f i < 0) (hj : 0 < f j) (hk : f k < 0) : False := by
    have hl := neg i hi
    have hr := neg k hk
    have h := hs j (by omega) (by omega) (by omega)
    rw [ite_eq_left (by omega)] at h
    exact h.asymm hj
  rintro ⟨g,hg,ha⟩
  have h01 : g 0 < g 1 := hg (by decide)
  have h12 : g 1 < g 2 := hg (by decide)
  have h23 : g 2 < g 3 := hg (by decide)
  have h₁ : f (g 0)*f (g 1) < 0 := ha 0
  have h₂ : f (g 1)*f (g 2) < 0 := ha 1
  have h₃ : f (g 2)*f (g 3) < 0 := ha 2
  rcases mul_neg_iff.mp h₂ with ⟨hp, hn⟩ | ⟨hn,hp⟩
  · exact impossible _ _ _ h01 h12 (neg_of_mul_neg_left h₁ hp.le) hp hn
  · exact impossible _ _ _ h12 h23 hn hp (neg_of_mul_neg_right h₃ hp.le)

lemma localCheck_sound {r d q l : ℝ} {R D Q : Box} {cutoff first last : ℕ}
    (hr : Holds R r) (hd : Holds D d) (hq : Holds Q q) (hdpos : 0 < d)
    (hkl : 0 < deriv (fun t => kernel t (r*d,1/2-d)) l)
    (hbeta : boundaryBeta (r*d,1/2-d) l = q*d)
    (hc : localCheck R D Q cutoff first last = true) :
    LocalArcSigns (r*d,1/2-d) l := by
  simp only [localCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hn,hR⟩,hQ⟩,hRQ⟩,hgap⟩,hhead⟩,htail⟩,hv⟩ := hc
  obtain ⟨hm,hm48,hfirst,hlast,hlastm⟩ := hn
  have hrpos := hr.positive hR
  have hqpos := hq.positive hQ
  have hsum := (hr.add hq).lt Holds.one hRQ
  have hhalf := Holds.one.div Holds.two
  have hab := (hr.mul hd).lt (hhalf.sub hd) hgap
  have hs := (hold_support hr hd hq cutoff).positive htail
  have hstep := ((hhalf.add hd).mul ((Holds.num cutoff).add Holds.one)).le (Holds.num cutoff) hv
  have tail (n : ℕ) (hn : cutoff ≤ n) : 0 < coeff n (r*d,1/2-d) (q*d) :=
    coeff_tail hrpos.le hdpos hqpos.le hab hm hs hstep hn
  have h1 : 0 < coeff 1 (r*d,1/2-d) (q*d) := by
    rw [Arc.coeff_one, show 2*(1/2-r*d-(1/2-d))*(1/2-r*d-(1/2-d)-q*d) =
      2*d^2*(1-r)*(1-r-q) by ring]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hdpos))
      (by linarith only [hsum,hqpos])) (by linarith only [hsum])
  unfold LocalArcSigns
  rw [hbeta]
  refine ⟨hkl,mul_pos hqpos hdpos,h1,?_,fun n hn => tail n (by omega)⟩
  apply sign_changes hlast _ (by simp)
  intro n hn hnf hnl
  by_cases h48 : n < 48
  · simp only [ite_eq_right (by omega : n ≠ 0), h48, ↓reduceIte]
    by_cases ht : cutoff ≤ n
    · rw [ite_eq_right (by omega)]
      exact tail n ht
    by_cases hn1 : n = 1
    · subst n
      rw [ite_eq_right (by omega)]
      exact h1
    have h := List.all_eq_true.mp hhead (n-2) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at h
    simp only [headCheck, hnf, hnl, false_or, ↓reduceIte] at h
    have hC := hold_coefficient hr hd hq n
    rw [coefficient_scaled hab hn]
    split <;> rename_i he
    · rw [ite_eq_left he] at h
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos hdpos) (hC.negative h)
    · rw [ite_eq_right he] at h
      exact mul_pos (sq_pos_of_pos hdpos) (hC.positive h)
  · simp only [ite_eq_right (by omega : n ≠ 0), ite_eq_right h48,
      ite_eq_right (by omega : ¬(first < n ∧ n < last))]
    exact one_pos

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
