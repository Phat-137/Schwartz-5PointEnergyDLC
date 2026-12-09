import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.SignsCheck
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.SignsTail

/-!
# Local coefficient signs on both off-diagonal charts
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open Fixed FivePointMonotone.PhaseDiagram.Domain
noncomputable section

/-- Any alternating sequence of length four contains a negative,
positive, negative subsequence. Such a subsequence cannot straddle a
free coefficient at the right end of a negative block. -/
private lemma sign_changes (f : ℕ → ℝ) (hf : f 0 = 0)
    (hs : ∀ n, 1 ≤ n → n ≠ 10 → if 6 ≤ n ∧ n ≤ 9 then f n < 0 else 0 < f n) :
    ¬ MoreThanSignChanges f 2 := by
  have neg (i : ℕ) (hi : f i < 0) : 6 ≤ i ∧ i ≤ 10 := by
    have hi₀ : i ≠ 0 := by rintro rfl; exact hi.ne hf
    by_contra! hc
    have h10 : i ≠ 10 := by omega
    have h := hs i (by omega) h10
    rw [ite_eq_right (by omega)] at h
    exact hi.asymm h
  have impossible (i j k : ℕ) (hij : i < j) (hjk : j < k)
      (hi : f i < 0) (hj : 0 < f j) (hk : f k < 0) : False := by
    have hl := neg i hi
    have hr := neg k hk
    have h := hs j (by omega) (by omega)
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

theorem localSigns_sound {a b l : ℝ} {X Y Q : Box}
    (ha : Holds X a) (hb : Holds Y b) (hq : Holds Q (boundaryBeta (a,b) l))
    (hkl : 0 < deriv (fun t => kernel t (a,b)) l)
    (hc : localSigns X Y Q = true) : LocalArcSigns (a,b) l := by
  let β := boundaryBeta (a,b) l
  have hhalf := Holds.one.div Holds.two
  have hthree : Holds 3 3 := by change Holds (Box.lit 3) _; simpa using Holds.num 3
  have hfour : Holds 4 4 := by change Holds (Box.lit 4) _; simpa using Holds.num 4
  have hsix : Holds 6 6 := by change Holds (Box.lit 6) _; simpa using Holds.num 6
  simp only [localSigns, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hX, hXY⟩, hY⟩, hQ⟩, h₁⟩, hhead⟩, hs⟩, hd⟩, hk⟩ := hc
  have ha' := ha.positive hX
  have hab := ha.lt hb hXY
  have hb' := hb.lt hhalf hY
  have hβ : 0 < β := hq.positive hQ
  have hfirst : 0 < coeff 1 (a,b) β := by
    have hsum : a+b+β < 1/2 := ((ha.add hb).add hq).lt hhalf h₁
    rw [coeff_one]
    exact mul_pos (mul_pos (by norm_num) (by linarith only [hsum, hβ]))
      (by linarith only [hsum])
  have hu := Holds.one.sub ha
  have hv := Holds.one.sub hb
  have hz := Holds.one.add (ha.mul hb)
  have htail (n : ℕ) (hn : 22 ≤ n) : 0 < coeff n (a,b) β :=
    positive_coeff_tail ha' hab hb' hβ (by decide : 1 ≤ 22)
      ((hsix.add (hthree.mul (hhalf.pow 22))).lt
        ((Holds.two.mul (hu.pow 22)).add (hfour.mul (hz.pow 22))) hs)
      ((hu.pow 22).le ((Holds.two.mul hb).mul (hz.pow 22)) hd)
      ((hb.mul (hv.pow 21)).le (ha.mul (hu.pow 21)) hk) hn
  refine ⟨hkl, hβ, hfirst, ?_, fun n hn => htail n (by omega)⟩
  apply sign_changes _ (by simp)
  intro n hn h10
  by_cases h48 : n < 48
  · simp only [ite_eq_right (by omega : n ≠ 0), h48, ↓reduceIte]
    by_cases ht : 22 ≤ n
    · rw [ite_eq_right (by omega)]
      exact htail n ht
    by_cases h1 : n = 1
    · subst n
      exact hfirst
    have h := List.all_eq_true.mp hhead (n-2) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at h
    have hX' : X.ok = true := (Bool.and_eq_true_iff.mp hX).1
    have hY' : Y.ok = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hY).1).1
    have hQ' : Q.ok = true := (Bool.and_eq_true_iff.mp hQ).1
    have hc := scaledCoeff_bound ha hb hq hX' hY' hQ' ha' hab hb' hβ n hn
    have hp : 0 < (b-a)*S*((S:ℝ)^2)^n :=
      mul_pos (mul_pos (sub_pos.mpr hab) Holds.spos) (pow_pos (pow_pos Holds.spos _) _)
    simp only [headCheck, h10, ↓reduceIte] at h
    split <;> rename_i he
    · rw [ite_eq_left he] at h
      exact neg_of_mul_neg_left (hc.2.trans_lt (Int.cast_lt_zero.mpr (of_decide_eq_true h))) hp.le
    · rw [ite_eq_right he] at h
      exact pos_of_mul_pos_left ((Int.cast_pos.mpr (of_decide_eq_true h)).trans_le hc.1) hp.le
  · simp only [ite_eq_right (by omega : n ≠ 0), ite_eq_right h48,
      ite_eq_right (by omega : ¬(6 ≤ n ∧ n ≤ 9))]
    exact one_pos

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
