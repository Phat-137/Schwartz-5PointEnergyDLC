import FivePointMonotone.TaskStatements.Lifts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Orders

open FivePointMonotone FivePointMonotone.OrderCertificate
open scoped BigOperators

private theorem dot_comm (x y : Point) : dot x y = dot y x := by
  simp only [dot, mul_comm]

private theorem ip_comm (X : Config) (i j : Fin 5) : ip X i j = ip X j i :=
  dot_comm (X i) (X j)

private theorem edge_lt_ten (i j : Fin 5) (hne : i ≠ j) : edge i.1 j.1 < 10 := by
  fin_cases i <;> fin_cases j <;> simp_all [edge, edges, vertices]

private theorem edgeInner_edge (X : Config) (i j : Fin 5) (hne : i ≠ j) :
    edgeInner X (edge i.1 j.1) = ip X i j := by
  fin_cases i <;> fin_cases j <;>
    simp_all [edge, edges, vertices, edgeInner, ip_comm]

private def stepLevel (q : RankOrder) (level : Nat) (c : Mask) : Mask :=
  (List.range 10).foldl (fun acc e => if q[e]! == level then acc ||| (1 <<< e) else acc) c

private def chainList (q : RankOrder) : Nat → List Mask
  | 0 => [0]
  | n + 1 =>
      let prev := chainList q n
      prev ++ [stepLevel q n (prev.getLast!)]

private theorem testBit_stepLevel_loop (q : RankOrder) (level : Nat) :
    ∀ (l : List Nat) (c : Mask) (e : Nat),
      (l.foldl (fun acc i => if q[i]! == level then acc ||| (1 <<< i) else acc) c).testBit e =
        (c.testBit e || (l.any fun i => (q[i]! == level) && (i == e)))
  | [], c, e => by simp
  | a :: l, c, e => by
      simp only [List.foldl_cons, List.any_cons]
      rw [testBit_stepLevel_loop q level l]
      by_cases h : (q[a]! == level) = true
      · simp only [h, ↓reduceIte, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases he : a = e
        · subst he
          simp
        · have hne : (a == e) = false := beq_false_of_ne he
          have hbit : (e ≥ a ∧ (1 : Nat).testBit (e - a) = true) ↔ False := by
            constructor
            · rintro ⟨hge, ht⟩
              have hpos : e - a ≠ 0 := by omega
              rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at ht
              exact hpos ht
            · intro hf; exact hf.elim
          have htb : (if e ≥ a then (1 : Nat).testBit (e - a) else false) = false := by
            by_cases hge : e ≥ a
            · simp only [hge, ↓reduceIte]
              cases h1 : (1 : Nat).testBit (e - a)
              · rfl
              · exact (hbit.mp ⟨hge, h1⟩).elim
            · simp [hge]
          simp [hne, htb]
      · have hf : (q[a]! == level) = false := Bool.eq_false_iff.mpr h
        simp [hf]

private theorem testBit_stepLevel (q : RankOrder) (level : Nat) (c : Mask) (e : Nat) :
    (stepLevel q level c).testBit e = (c.testBit e || (decide (e < 10) && (q[e]! == level))) := by
  unfold stepLevel
  rw [testBit_stepLevel_loop]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hq, rfl⟩
    exact ⟨hi, hq⟩
  · rintro ⟨he, hq⟩
    exact ⟨e, he, hq, rfl⟩

private theorem chainList_length (q : RankOrder) (n : Nat) :
    (chainList q n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chainList, ih]

private theorem chainList_getElem_lt (q : RankOrder) (n : Nat) (i : Nat) (hi : i < n + 1) :
    (chainList q (n + 1))[i]'(by rw [chainList_length]; omega) =
      (chainList q n)[i]'(by rw [chainList_length]; omega) := by
  simp only [chainList]
  rw [List.getElem_append_left (by rw [chainList_length]; exact hi)]

private theorem chainList_getLast (q : RankOrder) (n : Nat) :
    (chainList q n).getLast! = (chainList q n)[n]'(by rw [chainList_length]; omega) := by
  have hne : chainList q n ≠ [] := by
    intro h
    have := chainList_length q n
    simp [h] at this
  rw [List.getLast!_eq_getLast_of_ne_nil hne, List.getLast_eq_getElem]
  congr 1
  simp [chainList_length]

private theorem chainList_getElem_last (q : RankOrder) (n : Nat) :
    (chainList q (n + 1))[n + 1]'(by rw [chainList_length]; omega) =
      stepLevel q n ((chainList q n)[n]'(by rw [chainList_length]; omega)) := by
  simp only [chainList]
  rw [List.getElem_append_right (by rw [chainList_length]; omega)]
  simp [chainList_length, chainList_getLast]

private theorem testBit_chainList (q : RankOrder) (n : Nat) (r : Nat) (hr : r ≤ n) (e : Nat) :
    ((chainList q n)[r]'(by rw [chainList_length]; omega)).testBit e =
      (decide (e < 10) && decide (q[e]! < r)) := by
  induction n generalizing r with
  | zero =>
      have hr0 : r = 0 := by omega
      subst hr0
      simp [chainList]
  | succ n ih =>
      by_cases hlt : r < n + 1
      · rw [chainList_getElem_lt q n r hlt]
        exact ih r (by omega)
      · have heq : r = n + 1 := by omega
        subst heq
        rw [chainList_getElem_last, testBit_stepLevel, ih n (le_refl n)]
        by_cases he : e < 10
        · simp only [he, decide_true, Bool.true_and]
          by_cases h1 : q[e]! < n
          · have h2 : q[e]! < n + 1 := by omega
            simp [h1, h2]
          · by_cases h2 : q[e]! = n
            · simp [h1, h2]
            · have h3 : ¬ (q[e]! < n + 1) := by omega
              simp [h1, h2, h3]
        · simp [he]

private theorem forIn_range_stepLevel (q : RankOrder) (level : Nat) (c : Mask) :
    (Id.run do
      let mut acc := c
      for e in [0:10] do
        if q[e]! == level then acc := acc ||| (1 <<< e)
      return acc) = stepLevel q level c := by
  rfl

private theorem chain_toList_eq (q : RankOrder) :
    (chain q).toList = chainList q (q.foldl max 0 + 1) := by
  unfold chain
  set m := q.foldl max 0
  suffices ∀ (k : Nat),
      (Id.run do
        let mut ch := #[0]
        let mut c := 0
        for level in [0:k] do
          for e in [0:10] do
            if q[e]! == level then c := c ||| (1 <<< e)
          ch := ch.push c
        return (ch.toList, c)) = (chainList q k, (chainList q k).getLast!) by
    have h := congrArg Prod.fst (this (m + 1))
    simpa [Id.run] using h
  intro k
  induction k with
  | zero =>
      simp [chainList, Std.Range.forIn, Std.Range.forIn.loop]
  | succ k ih =>
      have hstep :
          ∀ (init_ch : Array Mask) (init_c : Mask),
          (Id.run do
            let mut ch := init_ch
            let mut c := init_c
            for level in [0:k + 1] do
              for e in [0:10] do
                if q[e]! == level then c := c ||| (1 <<< e)
              ch := ch.push c
            return (ch.toList, c)) =
          (let (ch', c') := (Id.run do
            let mut ch := init_ch
            let mut c := init_c
            for level in [0:k] do
              for e in [0:10] do
                if q[e]! == level then c := c ||| (1 <<< e)
              ch := ch.push c
            return (ch, c))
           let c'' := stepLevel q k c'
           ((ch'.push c'').toList, c'')) := by
        intro init_ch init_c
        -- Expand `for level in [0:k+1]` via `List.range`
        have hloop : ∀ (n start : Nat) (s : Array Mask × Mask),
            Std.Range.forIn.loop (m := Id)
              (fun level (st : Array Mask × Mask) =>
                let c' := stepLevel q level st.2
                ForInStep.yield (st.1.push c', c'))
              { start := start, stop := start + n, step := 1, step_pos := Nat.zero_lt_one }
              n (Nat.le_refl n) start s =
            (List.range n).foldl
              (fun (st : Array Mask × Mask) i =>
                let c' := stepLevel q (start + i) st.2
                (st.1.push c', c'))
              s := by
          intro n
          induction n with
          | zero =>
              intro start s
              simp [Std.Range.forIn.loop]
          | succ n ihn =>
              intro start s
              simp only [Std.Range.forIn.loop, Nat.add_assoc, Nat.add_comm 1 n,
                show start < start + (n + 1) by omega, ↓reduceDIte,
                List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
              have h1 := ihn (start + 1) (s.1.push (stepLevel q start s.2), stepLevel q start s.2)
              convert h1 using 2
              · omega
              · funext st i
                simp [Nat.add_assoc, Nat.add_comm 1 i]
        have hinner : ∀ (level : Nat) (c : Mask),
            Std.Range.forIn.loop (m := Id)
              (fun e (acc : Mask) =>
                ForInStep.yield (if q[e]! == level then acc ||| (1 <<< e) else acc))
              { start := 0, stop := 10, step := 1, step_pos := Nat.zero_lt_one }
              10 (Nat.le_refl 10) 0 c = stepLevel q level c := by
          intro level c
          rfl
        simp only [Id.run, forIn, Std.Range.forIn, bind, pure, hinner]
        have hl1 := hloop (k + 1) 0 (init_ch, init_c)
        have hl0 := hloop k 0 (init_ch, init_c)
        simp only [Nat.zero_add] at hl1 hl0
        rw [hl1, hl0, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep]
      have hih : (Id.run do
        let mut ch := #[0]
        let mut c := 0
        for level in [0:k] do
          for e in [0:10] do
            if q[e]! == level then c := c ||| (1 <<< e)
          ch := ch.push c
        return (ch.toList, c)) = (chainList q k, (chainList q k).getLast!) := ih
      simp only [Prod.mk.injEq] at hih ⊢
      rcases hih with ⟨hch, hc⟩
      constructor
      · simp only [Array.toList_push, hch, hc, chainList]
      · simp only [hc, chainList]
        rw [List.getLast!_eq_getLast_of_ne_nil (by simp), List.getLast_append_singleton]

private theorem realizes_eq_of_rank_eq {X : Config} {q : RankOrder} (hR : Realizes X q)
    {e f : Nat} (he : e < 10) (hf : f < 10) (h : q[e]! = q[f]!) :
    edgeInner X e = edgeInner X f := by
  have h1 : ¬ (edgeInner X e < edgeInner X f) := by
    rw [hR e he f hf]; omega
  have h2 : ¬ (edgeInner X f < edgeInner X e) := by
    rw [hR f hf e he]; omega
  linarith

private theorem foldl_max_ge_of_mem {a : Array Nat} {i : Nat} (hi : i < a.size) :
    a[i]! ≤ a.foldl max 0 := by
  rw [← Array.foldl_toList]
  have hmem : a[i]! ∈ a.toList := by
    simp [getElem!_pos, hi]
  suffices ∀ (l : List Nat) (init : Nat),
      init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init by
    exact (this a.toList 0).2 _ hmem
  intro l
  induction l with
  | nil => intro init; exact ⟨le_refl _, by simp⟩
  | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, List.mem_cons]
      have ⟨h1, h2⟩ := ih (max init hd)
      refine ⟨le_trans (le_max_left init hd) h1, ?_⟩
      rintro x (rfl | hx)
      · exact le_trans (le_max_right init hd) h1
      · exact h2 x hx

private theorem exists_edge_of_level {q : RankOrder} (hv : validRank q = true)
    (r : Nat) (hr : r ≤ q.foldl max 0) :
    ∃ e < 10, q[e]! = r := by
  have hs : sortedMasks (chain q) = true := by
    simp [validRank] at hv; exact hv.2
  simp only [sortedMasks, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hs
  have hlen : (chain q).size = q.foldl max 0 + 2 := by
    rw [← Array.length_toList, chain_toList_eq, chainList_length]
  have hlt : (chain q)[r]! < (chain q)[r + 1]! := by
    have := hs.1.1 r (by omega)
    simpa using this
  by_contra hnone
  push_neg at hnone
  have heq : (chain q)[r]! = (chain q)[r + 1]! := by
    apply Nat.eq_of_testBit_eq
    intro e
    have h1 : (chain q)[r]! = (chainList q (q.foldl max 0 + 1))[r]'(by rw [chainList_length]; omega) := by
      rw [← Array.getElem_toList (h := by omega), getElem!_pos _ _ (by omega)]
      congr 1
      exact chain_toList_eq q
    have h2 : (chain q)[r + 1]! = (chainList q (q.foldl max 0 + 1))[r + 1]'(by rw [chainList_length]; omega) := by
      rw [← Array.getElem_toList (h := by omega), getElem!_pos _ _ (by omega)]
      congr 1
      exact chain_toList_eq q
    rw [h1, h2, testBit_chainList _ _ r (by omega), testBit_chainList _ _ (r + 1) (by omega)]
    by_cases he : e < 10
    · have hne := hnone e he
      simp only [he, decide_true, Bool.true_and]
      by_cases hlt' : q[e]! < r
      · have hlt2 : q[e]! < r + 1 := by omega
        simp [hlt', hlt2]
      · have hlt2 : ¬ (q[e]! < r + 1) := by omega
        simp [hlt', hlt2]
    · simp [he]
  omega

private theorem telescope_sub (f : Nat → ℝ) (a b : Nat) (hab : a ≤ b) :
    ((List.range' a (b - a)).map fun r => f (r + 1) - f r).sum = f b - f a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  simp only [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.range'_succ_eq_append, List.map_append, List.sum_append, ih]
      simp [Nat.add_assoc]
      ring

private theorem foldl_max_real_eq {X : Config} {q : RankOrder}
    (hR : Realizes X q) (hv : validRank q = true)
    (hIoo : ∀ e < 10, edgeInner X e ∈ Set.Ioo (-1 : ℝ) 1)
    (e_max : Nat) (he_max : e_max < 10) (hq_max : q[e_max]! = q.foldl max 0) :
    (List.range 10).foldl (fun t e => max t (edgeInner X e)) (-1) = edgeInner X e_max := by
  have hqsize : q.size = 10 := by
    simp [validRank] at hv; exact hv.1.1
  have hle_all : ∀ e < 10, edgeInner X e ≤ edgeInner X e_max := by
    intro e he
    have hqle : q[e]! ≤ q[e_max]! := by
      rw [hq_max]
      exact foldl_max_ge_of_mem (by omega)
    by_cases hlt : q[e]! < q[e_max]!
    · exact le_of_lt ((hR e he e_max he_max).mpr hlt)
    · exact le_of_eq (realizes_eq_of_rank_eq hR he he_max (by omega))
  have h_inv : ∀ (l : List Nat) (init : ℝ),
      (∀ e ∈ l, e < 10) →
      init ≤ edgeInner X e_max →
      l.foldl (fun t e => max t (edgeInner X e)) init ≤ edgeInner X e_max ∧
      (e_max ∈ l → edgeInner X e_max ≤ l.foldl (fun t e => max t (edgeInner X e)) init) := by
    intro l
    induction l with
    | nil =>
        intro init _ hinit
        exact ⟨hinit, by simp⟩
    | cons hd tl ih =>
        intro init hl hinit
        have hhd : hd < 10 := hl hd (List.mem_cons_self _ _)
        have htl : ∀ e ∈ tl, e < 10 := fun e he => hl e (List.mem_cons_of_mem _ he)
        have hinit' : max init (edgeInner X hd) ≤ edgeInner X e_max :=
          max_le hinit (hle_all hd hhd)
        have ⟨h1, h2⟩ := ih (max init (edgeInner X hd)) htl hinit'
        refine ⟨h1, ?_⟩
        intro hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · have hge : ∀ (l' : List Nat) (x : ℝ), x ≤ l'.foldl (fun t e => max t (edgeInner X e)) x := by
            intro l'
            induction l' with
            | nil => intro x; exact le_refl x
            | cons a t iht =>
                intro x
                exact le_trans (le_max_left x _) (iht _)
          exact le_trans (le_max_right init (edgeInner X e_max)) (hge tl _)
        · exact h2 hmem
  have hinit0 : (-1 : ℝ) ≤ edgeInner X e_max := le_of_lt (hIoo e_max he_max).1
  have ⟨h1, h2⟩ := h_inv (List.range 10) (-1) (by simp) hinit0
  exact le_antisymm h1 (h2 (List.mem_range.mpr he_max))

theorem b07 : PrefixExpansion := by
  intro g X q hValid hReal hValidRank hEdges hMono
  set m := q.foldl max 0 with hm_def
  have hqsize : q.size = 10 := by
    simp [validRank] at hValidRank; exact hValidRank.1.1
  have hsorted : sortedMasks (chain q) = true := by
    simp [validRank] at hValidRank; exact hValidRank.2
  have hch_list : (chain q).toList = chainList q (m + 1) := chain_toList_eq q
  have hch_len : (chain q).size = m + 2 := by
    rw [← Array.length_toList, hch_list, chainList_length]
  have hch_strict : ∀ r₁ r₂, r₁ < r₂ → r₂ < m + 2 →
      (chainList q (m + 1))[r₁]'(by rw [chainList_length]; omega) <
      (chainList q (m + 1))[r₂]'(by rw [chainList_length]; omega) := by
    have hstep_lt : ∀ r, r < m + 1 →
        (chainList q (m + 1))[r]'(by rw [chainList_length]; omega) <
        (chainList q (m + 1))[r + 1]'(by rw [chainList_length]; omega) := by
      intro r hr
      simp only [sortedMasks, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hsorted
      have h := hsorted.1.1 r (by omega)
      simp only [decide_eq_true_eq] at h
      have h1 : (chain q)[r]! = (chainList q (m + 1))[r]'(by rw [chainList_length]; omega) := by
        rw [← Array.getElem_toList (h := by omega), getElem!_pos _ _ (by omega)]
        congr 1; exact hch_list
      have h2 : (chain q)[r + 1]! = (chainList q (m + 1))[r + 1]'(by rw [chainList_length]; omega) := by
        rw [← Array.getElem_toList (h := by omega), getElem!_pos _ _ (by omega)]
        congr 1; exact hch_list
      rwa [h1, h2] at h
    intro r₁ r₂ hlt hr₂
    induction r₂ with
    | zero => omega
    | succ r₂ ih =>
        by_cases h : r₁ = r₂
        · subst h; exact hstep_lt r₁ (by omega)
        · exact lt_trans (ih (by omega) (by omega)) (hstep_lt r₂ (by omega))
  have hch_inj : ∀ r₁ r₂ (h₁ : r₁ < m + 2) (h₂ : r₂ < m + 2),
      (chainList q (m + 1))[r₁]'(by rw [chainList_length]; exact h₁) =
      (chainList q (m + 1))[r₂]'(by rw [chainList_length]; exact h₂) → r₁ = r₂ := by
    intro r₁ r₂ h₁ h₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hch_strict r₁ r₂ hlt h₂; omega
    · have := hch_strict r₂ r₁ hgt h₁; omega
  have hch_0 : (chainList q (m + 1))[0]'(by rw [chainList_length]; omega) = 0 := by
    have := testBit_chainList q (m + 1) 0 (Nat.zero_le _)
    apply Nat.eq_of_testBit_eq
    intro e; rw [this e]; simp
  have hch_last : (chainList q (m + 1))[m + 1]'(by rw [chainList_length]; omega) = full := by
    simp only [sortedMasks, Bool.and_eq_true, beq_iff_eq] at hsorted
    have hb := hsorted.2
    rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem (by omega)] at hb
    injection hb with hb'
    have h2 : (chain q)[(chain q).size - 1]'(by omega) =
        (chainList q (m + 1))[m + 1]'(by rw [chainList_length]; omega) := by
      rw [← Array.getElem_toList (h := by omega)]
      congr 1
      · exact hch_list
      · omega
    rw [← h2]; exact hb'
  -- Define level inner product u(r)
  let rep : Nat → Nat := fun r => ((List.range 10).find? (fun e => q[e]! == r)).getD 0
  have hrep : ∀ r ≤ m, rep r < 10 ∧ q[rep r]! = r := by
    intro r hr
    obtain ⟨e, he, hqe⟩ := exists_edge_of_level hValidRank r hr
    have hex : ∃ a ∈ List.range 10, (q[a]! == r) = true :=
      ⟨e, List.mem_range.mpr he, beq_iff_eq.mpr hqe⟩
    cases hfind : (List.range 10).find? (fun a => q[a]! == r) with
    | none =>
        rw [List.find?_eq_none] at hfind
        exact absurd (beq_iff_eq.mpr hqe) (hfind e (List.mem_range.mpr he))
    | some a =>
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [rep, hfind, Option.getD_some]
        exact ⟨List.mem_range.mp hmem, beq_iff_eq.mp hpred⟩
  let u : Nat → ℝ := fun r => edgeInner X (rep r)
  have hu_eq : ∀ e < 10, edgeInner X e = u (q[e]!) := by
    intro e he
    have hle : q[e]! ≤ m := foldl_max_ge_of_mem (by omega)
    have ⟨hr1, hr2⟩ := hrep (q[e]!) hle
    exact realizes_eq_of_rank_eq hReal he hr1 hr2.symm
  have hu_strict : ∀ r₁ r₂, r₁ < r₂ → r₂ ≤ m → u r₁ < u r₂ := by
    intro r₁ r₂ hlt hr₂
    have ⟨h1a, h1b⟩ := hrep r₁ (by omega)
    have ⟨h2a, h2b⟩ := hrep r₂ hr₂
    rw [hReal (rep r₁) h1a (rep r₂) h2a, h1b, h2b]
    exact hlt
  have hu_Ioo : ∀ r ≤ m, u r ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro r hr
    exact (hEdges (rep r) (hrep r hr).1).1
  have hgu_pos : ∀ r ≤ m, 0 < g (u r) := by
    intro r hr
    exact (hEdges (rep r) (hrep r hr).1).2
  have hgm_pos : 0 < g (u m) := hgu_pos m (le_refl m)
  have hmax_eq : (List.range 10).foldl (fun t e => max t (edgeInner X e)) (-1) = u m := by
    have ⟨h1, h2⟩ := hrep m (le_refl m)
    exact foldl_max_real_eq hReal hValidRank (fun e he => (hEdges e he).1) (rep m) h1 h2
  -- Define h_idx and v_idx on chain indices 0 .. m+1
  let hIdx : Nat → ℝ := fun r =>
    if r = 0 then 1
    else if r ≤ m then u r - u (r - 1)
    else if r = m + 1 then 1 - u m
    else 0
  let vIdx : Nat → ℝ := fun r =>
    if r = 0 then g (u 0) / g (u m)
    else if r ≤ m then (g (u r) - g (u (r - 1))) / g (u m)
    else 0
  let h : Mask → ℝ := fun c =>
    match (chainList q (m + 1)).idxOf? c with
    | some r => hIdx r
    | none => 0
  let v : Mask → ℝ := fun c =>
    match (chainList q (m + 1)).idxOf? c with
    | some r => vIdx r
    | none => 0
  have hch_nodup : (chainList q (m + 1)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < m + 2 := by rw [← chainList_length q (m + 1)]; exact i.2
    have hj : j.1 < m + 2 := by rw [← chainList_length q (m + 1)]; exact j.2
    exact Fin.ext (hch_inj i.1 j.1 hi hj hij)
  have hidx_get : ∀ r (hr : r < m + 2),
      (chainList q (m + 1)).idxOf? ((chainList q (m + 1))[r]'(by rw [chainList_length]; exact hr)) = some r := by
    intro r hr
    rw [List.idxOf?_eq_some_iff]
    refine ⟨by rw [chainList_length]; exact hr, rfl, ?_⟩
    intro j hj heq
    have := hch_inj j r (by omega) hr heq
    omega
  have hh_at : ∀ r (hr : r < m + 2),
      h ((chainList q (m + 1))[r]'(by rw [chainList_length]; exact hr)) = hIdx r := by
    intro r hr; simp [h, hidx_get r hr]
  have hv_at : ∀ r (hr : r < m + 2),
      v ((chainList q (m + 1))[r]'(by rw [chainList_length]; exact hr)) = vIdx r := by
    intro r hr; simp [v, hidx_get r hr]
  have hmem_iff : ∀ c, (chain q).contains c = true ↔ c ∈ chainList q (m + 1) := by
    intro c
    rw [Array.contains_iff_mem, ← Array.mem_toList_iff, hch_list]
  have hhIdx_pos : ∀ r < m + 2, 0 < hIdx r := by
    intro r hr
    by_cases h0 : r = 0
    · simp [hIdx, h0]
    · by_cases hm : r ≤ m
      · simp only [hIdx, h0, ↓reduceIte, hm]
        have := hu_strict (r - 1) r (by omega) hm
        linarith
      · have hm1 : r = m + 1 := by omega
        simp only [hIdx, h0, ↓reduceIte, hm, hm1]
        have := (hu_Ioo m (le_refl m)).2
        linarith
  have hvIdx_pos : ∀ r < m + 1, 0 < vIdx r := by
    intro r hr
    by_cases h0 : r = 0
    · simp only [vIdx, h0, ↓reduceIte]
      exact div_pos (hgu_pos 0 (Nat.zero_le m)) hgm_pos
    · have hm : r ≤ m := by omega
      simp only [vIdx, h0, ↓reduceIte, hm]
      have hlt := hu_strict (r - 1) r (by omega) hm
      have hg := hMono (hu_Ioo (r - 1) (by omega)) (hu_Ioo r hm) hlt
      exact div_pos (sub_pos.mpr hg) hgm_pos
  have hvIdx_last : vIdx (m + 1) = 0 := by
    simp [vIdx]
  -- Helper: chainList equals (List.range (m+2)).map (fun r => chainList[r])
  have hch_map : chainList q (m + 1) =
      (List.range (m + 2)).map (fun r => (chainList q (m + 1)).getD r 0) := by
    apply List.ext_getElem
    · simp [chainList_length]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
  have hgetD_eq : ∀ r (hr : r < m + 2),
      (chainList q (m + 1)).getD r 0 = (chainList q (m + 1))[r]'(by rw [chainList_length]; exact hr) := by
    intro r hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [chainList_length]; exact hr), Option.getD_some]
  refine ⟨h, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. distanceEmpty
  · rw [← hch_0, hh_at 0 (by omega)]
    simp [hIdx]
  -- 2. distanceSupport
  · intro c
    cases hidx : (chainList q (m + 1)).idxOf? c with
    | none =>
        have hnot : c ∉ chainList q (m + 1) := List.idxOf?_eq_none_iff.mp hidx
        simp [h, hidx, hmem_iff, hnot]
    | some r =>
        have ⟨hr_len, hcr, _⟩ := List.idxOf?_eq_some_iff.mp hidx
        have hr : r < m + 2 := by rw [← chainList_length q (m + 1)]; exact hr_len
        have hmem : c ∈ chainList q (m + 1) := by rw [← hcr]; exact List.getElem_mem hr_len
        have hpos : 0 < hIdx r := hhIdx_pos r hr
        simp [h, hidx, hmem_iff, hmem, le_of_lt hpos, hpos]
  -- 3. forceSupport
  · intro c
    cases hidx : (chainList q (m + 1)).idxOf? c with
    | none =>
        have hnot : c ∉ chainList q (m + 1) := List.idxOf?_eq_none_iff.mp hidx
        simp [v, hidx, hmem_iff, hnot]
    | some r =>
        have ⟨hr_len, hcr, _⟩ := List.idxOf?_eq_some_iff.mp hidx
        have hr : r < m + 2 := by rw [← chainList_length q (m + 1)]; exact hr_len
        have hmem : c ∈ chainList q (m + 1) := by rw [← hcr]; exact List.getElem_mem hr_len
        by_cases hlast : r = m + 1
        · subst hlast
          have hcfull : c = full := by rw [← hcr, hch_last]
          simp [v, hidx, hvIdx_last, hcfull]
        · have hlt : r < m + 1 := by omega
          have hpos : 0 < vIdx r := hvIdx_pos r hlt
          have hne : c ≠ full := by
            intro hcf
            have heq := hch_inj r (m + 1) hr (by omega) (by rw [hcr, hcf, hch_last])
            exact hlast heq
          simp [v, hidx, hmem_iff, hmem, hne, le_of_lt hpos, hpos]
  -- 4. forceTotal
  · rw [hch_list, hch_map, List.map_map]
    have hmap : ((List.range (m + 2)).map (v ∘ fun r => (chainList q (m + 1)).getD r 0)) =
        (List.range (m + 2)).map vIdx := by
      apply List.map_congr_left
      intro r hr
      have hr' : r < m + 2 := List.mem_range.mp hr
      simp only [Function.comp_apply, hgetD_eq r hr', hv_at r hr']
    rw [hmap, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, hvIdx_last, add_zero]
    rw [show List.range (m + 1) = 0 :: List.range' 1 m by
      rw [← List.range'_eq_range, List.range'_succ]]
    rw [List.map_cons, List.sum_cons]
    have htele : ((List.range' 1 m).map vIdx).sum =
        ((List.range' 0 m).map fun r => g (u (r + 1)) / g (u m) - g (u r) / g (u m)).sum := by
      have h1 : List.range' 1 m = (List.range' 0 m).map (· + 1) := by
        rw [List.map_add_range']
      rw [h1, List.map_map]
      congr 1
      apply List.map_congr_left
      intro r hr
      simp only [List.mem_range'] at hr
      have hlt : r + 1 ≤ m := by omega
      simp only [Function.comp_apply, vIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, hlt, Nat.add_sub_cancel, sub_div]
    rw [htele, show m = m - 0 from (Nat.sub_zero m).symm,
      telescope_sub (fun r => g (u r) / g (u m)) 0 m (Nat.zero_le m)]
    simp only [vIdx, ↓reduceIte]
    have hne : g (u m) ≠ 0 := ne_of_gt hgm_pos
    field_simp [hne]
    ring
  -- 5. gram
  · intro i j
    rw [← hch_0, hh_at 0 (by omega)]
    simp only [hIdx, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, sub_zero, ip, hValid.1 i]
    · simp only [hij, ↓reduceIte]
      set e := edge i.1 j.1
      have he : e < 10 := edge_lt_ten i j hij
      have hipe : ip X i j = edgeInner X e := (edgeInner_edge X i j hij).symm
      set k := q[e]!
      have hk : k ≤ m := foldl_max_ge_of_mem (by omega)
      rw [hch_list, hch_map, List.filter_map, List.map_map]
      have hfilt : (List.range (m + 2)).filter
          ((fun c => hasEdge c e) ∘ fun r => (chainList q (m + 1)).getD r 0) =
          List.range' (k + 1) (m + 1 - k) := by
        have hpred : ∀ r < m + 2,
            hasEdge ((chainList q (m + 1)).getD r 0) e = decide (k < r) := by
          intro r hr
          rw [hgetD_eq r hr, hasEdge, testBit_chainList q (m + 1) r (by omega) e]
          simp [he, k]
        have hsplit : List.range (m + 2) = List.range (k + 1) ++ List.range' (k + 1) (m + 1 - k) := by
          rw [← List.range'_eq_range, ← List.range'_eq_range, ← List.range'_append]
          congr 1; omega
        rw [hsplit, List.filter_append]
        have hleft : (List.range (k + 1)).filter
            ((fun c => hasEdge c e) ∘ fun r => (chainList q (m + 1)).getD r 0) = [] := by
          rw [List.filter_eq_nil_iff]
          intro r hr
          have hr' : r < k + 1 := List.mem_range.mp hr
          simp only [Function.comp_apply, hpred r (by omega), decide_eq_true_eq]
          omega
        have hright : (List.range' (k + 1) (m + 1 - k)).filter
            ((fun c => hasEdge c e) ∘ fun r => (chainList q (m + 1)).getD r 0) =
            List.range' (k + 1) (m + 1 - k) := by
          rw [List.filter_eq_self]
          intro r hr
          simp only [List.mem_range'] at hr
          simp only [Function.comp_apply, hpred r (by omega), decide_eq_true_eq]
          omega
        rw [hleft, hright, List.nil_append]
      rw [hfilt]
      have hmap : ((List.range' (k + 1) (m + 1 - k)).map
          (h ∘ fun r => (chainList q (m + 1)).getD r 0)) =
          (List.range' (k + 1) (m + 1 - k)).map hIdx := by
        apply List.map_congr_left
        intro r hr
        simp only [List.mem_range'] at hr
        have hr' : r < m + 2 := by omega
        simp only [Function.comp_apply, hgetD_eq r hr', hh_at r hr']
      rw [hmap]
      have hsplit2 : List.range' (k + 1) (m + 1 - k) =
          List.range' (k + 1) (m - k) ++ [m + 1] := by
        have hlen2 : m + 1 - k = (m - k) + 1 := by omega
        rw [hlen2, List.range'_succ_eq_append]
        congr 2; omega
      rw [hsplit2, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hlast_val : hIdx (m + 1) = 1 - u m := by
        simp only [hIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          show ¬ (m + 1 ≤ m) by omega]
      have htele : ((List.range' (k + 1) (m - k)).map hIdx).sum =
          ((List.range' k (m - k)).map fun r => u (r + 1) - u r).sum := by
        have h1 : List.range' (k + 1) (m - k) = (List.range' k (m - k)).map (· + 1) := by
          rw [List.map_add_range']
        rw [h1, List.map_map]
        congr 1
        apply List.map_congr_left
        intro r hr
        simp only [List.mem_range'] at hr
        have hlt : r + 1 ≤ m := by omega
        simp only [Function.comp_apply, hIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, hlt, Nat.add_sub_cancel]
      rw [hlast_val, htele, telescope_sub u k m hk, hipe, hu_eq e he]
      ring
  -- 6. force
  · intro i j hij
    set e := edge i.1 j.1
    have he : e < 10 := edge_lt_ten i j hij
    have hipe : ip X i j = edgeInner X e := (edgeInner_edge X i j hij).symm
    set k := q[e]!
    have hk : k ≤ m := foldl_max_ge_of_mem (by omega)
    rw [hmax_eq, hipe, hu_eq e he, hch_list, hch_map, List.filter_map, List.map_map]
    have hfilt : (List.range (m + 2)).filter
        ((fun c => !hasEdge c e) ∘ fun r => (chainList q (m + 1)).getD r 0) =
        List.range (k + 1) := by
      have hpred : ∀ r < m + 2,
          (!hasEdge ((chainList q (m + 1)).getD r 0) e) = decide (r ≤ k) := by
        intro r hr
        rw [hgetD_eq r hr, hasEdge, testBit_chainList q (m + 1) r (by omega) e]
        simp only [he, decide_true, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq]
        by_cases hle : r ≤ k
        · simp [hle, show ¬ (k < r) by omega]
        · simp [hle, show k < r by omega]
      have hsplit : List.range (m + 2) = List.range (k + 1) ++ List.range' (k + 1) (m + 1 - k) := by
        rw [← List.range'_eq_range, ← List.range'_eq_range, ← List.range'_append]
        congr 1; omega
      rw [hsplit, List.filter_append]
      have hleft : (List.range (k + 1)).filter
          ((fun c => !hasEdge c e) ∘ fun r => (chainList q (m + 1)).getD r 0) =
          List.range (k + 1) := by
        rw [List.filter_eq_self]
        intro r hr
        have hr' : r < k + 1 := List.mem_range.mp hr
        simp only [Function.comp_apply, hpred r (by omega), decide_eq_true_eq]
        omega
      have hright : (List.range' (k + 1) (m + 1 - k)).filter
          ((fun c => !hasEdge c e) ∘ fun r => (chainList q (m + 1)).getD r 0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        simp only [List.mem_range'] at hr
        simp only [Function.comp_apply, hpred r (by omega), decide_eq_true_eq]
        omega
      rw [hleft, hright, List.append_nil]
    rw [hfilt]
    have hmap : ((List.range (k + 1)).map
        (v ∘ fun r => (chainList q (m + 1)).getD r 0)) =
        (List.range (k + 1)).map vIdx := by
      apply List.map_congr_left
      intro r hr
      have hr' : r < k + 1 := List.mem_range.mp hr
      simp only [Function.comp_apply, hgetD_eq r (by omega), hv_at r (by omega)]
    rw [hmap, show List.range (k + 1) = 0 :: List.range' 1 k by
      rw [← List.range'_eq_range, List.range'_succ]]
    rw [List.map_cons, List.sum_cons]
    have htele : ((List.range' 1 k).map vIdx).sum =
        ((List.range' 0 k).map fun r => g (u (r + 1)) / g (u m) - g (u r) / g (u m)).sum := by
      have h1 : List.range' 1 k = (List.range' 0 k).map (· + 1) := by
        rw [List.map_add_range']
      rw [h1, List.map_map]
      congr 1
      apply List.map_congr_left
      intro r hr
      simp only [List.mem_range'] at hr
      have hlt : r + 1 ≤ m := by omega
      simp only [Function.comp_apply, vIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, hlt, Nat.add_sub_cancel, sub_div]
    rw [htele, show k = k - 0 from (Nat.sub_zero k).symm,
      telescope_sub (fun r => g (u r) / g (u m)) 0 k (Nat.zero_le k)]
    simp only [vIdx, ↓reduceIte]
    ring

end FivePointMonotone.Solutions.Orders
