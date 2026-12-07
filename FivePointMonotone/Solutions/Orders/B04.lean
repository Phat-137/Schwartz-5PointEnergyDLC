import FivePointMonotone.TaskStatements.Lifts
import FivePointMonotone.Solutions.Foundation.F5
import FivePointMonotone.Solutions.Geometry.G11
import Std.Data.HashMap.Lemmas

namespace FivePointMonotone.Solutions.Orders

open FivePointMonotone
open FivePointMonotone.Foundation
open FivePointMonotone.Geometry
open FivePointMonotone.OrderCertificate
open scoped BigOperators

noncomputable section

/-! ### Part 1: Imperative loop eliminators, `normalized`, and `maskIndex` (shared with B08) -/

lemma forIn_list_yield {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    Id.run (forIn l init (fun x s => pure (ForInStep.yield (f s x)))) = l.foldl f init := by
  induction l generalizing init with
  | nil => rfl
  | cons _ _ _ => simp

lemma forIn_array_yield {α β : Type} (arr : Array α) (init : β) (f : β → α → β) :
    Id.run (forIn arr init (fun x s => pure (ForInStep.yield (f s x)))) = arr.toList.foldl f init := by
  rw [← Array.forIn_toList]
  exact forIn_list_yield arr.toList init f

lemma forIn_range_yield {β : Type} (n : ℕ) (init : β) (f : β → ℕ → β) :
    Id.run (forIn [:n] init (fun i s => pure (ForInStep.yield (f s i)))) =
      (List.range n).foldl f init := by
  simp [List.range_eq_range']

lemma foldl_preserve_forall {α β : Type} {P : β → Prop} (l : List α) (init : Array β)
    (g : Array β → α → Array β)
    (hinit : ∀ b ∈ init.toList, P b)
    (hg : ∀ acc a, a ∈ l → (∀ b ∈ acc.toList, P b) → ∀ b ∈ (g acc a).toList, P b) :
    ∀ b ∈ (l.foldl g init).toList, P b := by
  induction l generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
      exact ih (g init hd)
        (hg init hd (.head _) hinit)
        (fun acc a ha hacc => hg acc a (.tail _ ha) hacc)

lemma rowValue_empty (y : ℕ → ℝ) : rowValue #[] y = 0 := by
  simp [rowValue]

lemma rowValue_append (r₁ r₂ : Row) (y : ℕ → ℝ) :
    rowValue (r₁ ++ r₂) y = rowValue r₁ y + rowValue r₂ y := by
  simp [rowValue, Array.toList_append, List.map_append, List.sum_append]

lemma rowValue_push (r : Row) (j : ℕ) (w : ℤ) (y : ℕ → ℝ) :
    rowValue (r.push (j, w)) y = rowValue r y + (w : ℝ) * y j := by
  simp [rowValue, Array.toList_push, List.map_append, List.sum_append]

lemma rowValue_singleton (j : ℕ) (w : ℤ) (y : ℕ → ℝ) :
    rowValue #[(j, w)] y = (w : ℝ) * y j := by
  simp [rowValue]

lemma foldl_rowValue_add {α : Type} (l : List α) (init : Row) (g : Row → α → Row)
    (val : α → ℝ) (y : ℕ → ℝ)
    (hg : ∀ r a, a ∈ l → rowValue (g r a) y = rowValue r y + val a) :
    rowValue (l.foldl g init) y = rowValue init y + (l.map val).sum := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (g init hd) (fun r a ha => hg r a (.tail _ ha)), hg init hd (.head _)]
      ring

private lemma pairwise_beq_false_nodup_fst :
    ∀ {l : List (ℕ × ℤ)}, List.Pairwise (fun a b => (a.1 == b.1) = false) l →
      (l.map Prod.fst).Nodup
  | [], _ => List.Pairwise.nil
  | a :: tl, h => by
      rw [List.pairwise_cons] at h
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
      refine ⟨?_, pairwise_beq_false_nodup_fst h.2⟩
      intro b hb heq
      have hbf := h.1 b hb
      simp [heq] at hbf

private lemma list_nodup_fst_sum_eq_finset :
    ∀ (l : List (ℕ × ℤ)) (S : Finset ℕ),
      (l.map Prod.fst).Nodup →
      (∀ p ∈ l, p.2 ≠ 0 → p.1 ∈ S) →
      ∀ (g : ℕ → ℤ),
      (∀ j ∈ S, g j ≠ 0 → (j, g j) ∈ l) →
      (∀ p ∈ l, p.2 = g p.1) →
      ∀ (y : ℕ → ℝ),
      ((l.filter (fun x => x.2 != 0)).map fun (j, w) => (w : ℝ) * y j).sum =
        ∑ j ∈ S, ((g j : ℤ) : ℝ) * y j
  | [], S, _, _, g, hmem, _, y => by
      simp only [List.filter_nil, List.map_nil, List.sum_nil]
      symm
      refine Finset.sum_eq_zero fun j hj => ?_
      have hgj : g j = 0 := by
        by_contra hne
        exact List.not_mem_nil (hmem j hj hne)
      simp [hgj]
  | (k, v) :: tl, S, hnodup, hsub, g, hmem, hval, y => by
      rw [List.map_cons, List.nodup_cons] at hnodup
      have hvk : v = g k := hval (k, v) (.head _)
      by_cases hv : v = 0
      · have hgk : g k = 0 := hvk.symm.trans hv
        have hflt : ((k, v) :: tl).filter (fun x => x.2 != 0) = tl.filter (fun x => x.2 != 0) := by
          simp [hv]
        rw [hflt]
        refine list_nodup_fst_sum_eq_finset tl S hnodup.2
          (fun p hp hp0 => hsub p (.tail _ hp) hp0) g ?_
          (fun p hp => hval p (.tail _ hp)) y
        intro j hj hgj
        have hjk : j ≠ k := fun h => hgj (h ▸ hgk)
        rcases List.mem_cons.mp (hmem j hj hgj) with heq | htl
        · exact absurd (Prod.mk.inj heq).1 hjk
        · exact htl
      · have hv_bne : (v != 0) = true := bne_iff_ne.mpr hv
        have hkS : k ∈ S := hsub (k, v) (.head _) hv
        have hflt : ((k, v) :: tl).filter (fun x => x.2 != 0) =
            (k, v) :: tl.filter (fun x => x.2 != 0) := by
          simp [hv_bne]
        rw [hflt, List.map_cons, List.sum_cons]
        have ih := list_nodup_fst_sum_eq_finset tl (S.erase k) hnodup.2
          (fun p hp hp0 => by
            refine Finset.mem_erase.mpr ⟨?_, hsub p (.tail _ hp) hp0⟩
            intro heq
            exact hnodup.1 (heq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
          g
          (fun j hj hgj => by
            rcases Finset.mem_erase.mp hj with ⟨hjk, hjS⟩
            rcases List.mem_cons.mp (hmem j hjS hgj) with heq | htl
            · exact absurd (Prod.mk.inj heq).1 hjk
            · exact htl)
          (fun p hp => hval p (.tail _ hp)) y
        rw [ih, hvk, ← Finset.add_sum_erase S (fun j => ((g j : ℤ) : ℝ) * y j) hkS]

private lemma foldl_insert_accum (l : List Entry) (coords : Std.HashMap ℕ ℤ) (S : Finset ℕ)
    (hS_l : ∀ p ∈ l, p.1 ∈ S)
    (hS_c : ∀ j, coords.getD j 0 ≠ 0 → j ∈ S)
    (y : ℕ → ℝ) :
    let out := l.foldl (fun (m : Std.HashMap ℕ ℤ) (x : Entry) =>
      m.insert x.1 (m.getD x.1 0 + x.2)) coords
    (∀ j, out.getD j 0 ≠ 0 → j ∈ S) ∧
      ∑ j ∈ S, ((out.getD j 0 : ℤ) : ℝ) * y j =
        (∑ j ∈ S, ((coords.getD j 0 : ℤ) : ℝ) * y j) +
          (l.map fun (j, w) => (w : ℝ) * y j).sum := by
  induction l generalizing coords with
  | nil =>
      refine ⟨hS_c, ?_⟩
      simp
  | cons hd tl ih =>
      rcases hd with ⟨i, c⟩
      have hiS : i ∈ S := hS_l (i, c) (.head _)
      let coords' := coords.insert i (coords.getD i 0 + c)
      have hS_c' : ∀ j, coords'.getD j 0 ≠ 0 → j ∈ S := by
        intro j hj
        dsimp only [coords'] at hj
        rw [Std.HashMap.getD_insert] at hj
        by_cases hij : (i == j) = true
        · have : i = j := beq_iff_eq.mp hij
          exact this ▸ hiS
        · simp only [hij] at hj
          exact hS_c j hj
      have hsum_step : ∑ j ∈ S, ((coords'.getD j 0 : ℤ) : ℝ) * y j =
          (∑ j ∈ S, ((coords.getD j 0 : ℤ) : ℝ) * y j) + (c : ℝ) * y i := by
        rw [← Finset.add_sum_erase S _ hiS,
            ← Finset.add_sum_erase S (fun j => ((coords.getD j 0 : ℤ) : ℝ) * y j) hiS]
        have h_at_i : coords'.getD i 0 = coords.getD i 0 + c := by
          dsimp only [coords']
          rw [Std.HashMap.getD_insert]
          simp
        have h_erase : ∑ j ∈ S.erase i, ((coords'.getD j 0 : ℤ) : ℝ) * y j =
            ∑ j ∈ S.erase i, ((coords.getD j 0 : ℤ) : ℝ) * y j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji : (i == j) = false := beq_eq_false_iff_ne.mpr (Finset.mem_erase.mp hj).1.symm
          dsimp only [coords']
          rw [Std.HashMap.getD_insert, hji]
          simp
        rw [h_at_i, h_erase]
        push_cast
        ring
      obtain ⟨h_supp_out, h_sum_out⟩ :=
        ih coords' (fun p hp => hS_l p (.tail _ hp)) hS_c'
      refine ⟨h_supp_out, ?_⟩
      dsimp only [List.foldl_cons]
      rw [h_sum_out, hsum_step]
      simp only [List.map_cons, List.sum_cons]
      ring

/-- Merging duplicate indices and dropping zero entries via `normalized` preserves `rowValue`. -/
theorem rowValue_normalized (terms : Row) (y : ℕ → ℝ) :
    rowValue (normalized terms) y = rowValue terms y := by
  let S : Finset ℕ := (terms.toList.map Prod.fst).toFinset
  let step := fun (m : Std.HashMap ℕ ℤ) (x : Entry) => m.insert x.1 (m.getD x.1 0 + x.2)
  let out := terms.toList.foldl step ∅
  have hnorm : normalized terms = (out.toArray).filter (fun x => x.2 != 0) := by
    unfold normalized
    change Id.run (do
      let s ← forIn terms (∅ : Std.HashMap ℕ ℤ) fun x s =>
        pure (ForInStep.yield (step s x))
      pure ((s.toArray).filter (fun x => x.2 != 0))) = _
    have hrun := forIn_array_yield terms (∅ : Std.HashMap ℕ ℤ) step
    exact congrArg (fun s : Std.HashMap ℕ ℤ => (s.toArray).filter (fun x => x.2 != 0)) hrun
  rw [hnorm]
  unfold rowValue
  rw [Array.toList_filter, Std.HashMap.toList_toArray]
  have hS_l : ∀ p ∈ terms.toList, p.1 ∈ S := fun p hp =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hS_empty : ∀ j, (∅ : Std.HashMap ℕ ℤ).getD j 0 ≠ 0 → j ∈ S := by
    intro j hj
    rw [Std.HashMap.getD_empty] at hj
    exact absurd rfl hj
  obtain ⟨hout_supp, hout_sum⟩ := foldl_insert_accum terms.toList ∅ S hS_l hS_empty y
  have hempty_sum : ∑ j ∈ S, (((∅ : Std.HashMap ℕ ℤ).getD j 0 : ℤ) : ℝ) * y j = 0 := by
    simp [Std.HashMap.getD_empty]
  rw [hempty_sum, zero_add] at hout_sum
  have htoList := list_nodup_fst_sum_eq_finset out.toList S
    (pairwise_beq_false_nodup_fst Std.HashMap.distinct_keys_toList)
    (fun p hp hp0 => by
      have hget : out[p.1]? = some p.2 := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp
      have hgd : out.getD p.1 0 = p.2 := by rw [Std.HashMap.getD_eq_getD_getElem?, hget]; rfl
      exact hout_supp p.1 (hgd ▸ hp0))
    (fun j => out.getD j 0)
    (fun j _ hgj => by
      rw [Std.HashMap.getD_eq_getD_getElem?] at hgj ⊢
      cases hq : out[j]? with
      | none => simp [hq] at hgj
      | some v =>
          simp only [Option.getD_some]
          exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hq)
    (fun p hp => by
      have hget : out[p.1]? = some p.2 := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp
      rw [Std.HashMap.getD_eq_getD_getElem?, hget]
      rfl)
    y
  exact htoList.trans hout_sum

/-- Generic lookup lemma for `foldl (fun (map, i) c => (map.insert c i, i + 1))` on a `Nodup` list.
Shared by `maskIndex` in `B04` and `idx` in `B08`. -/
theorem foldl_insert_index_getElem? {α : Type} [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α] :
    ∀ (l : List α) (map₀ : Std.HashMap α ℕ) (offset : ℕ),
      l.Nodup →
      let res := (l.foldl (fun (acc : Std.HashMap α ℕ × ℕ) c => (acc.1.insert c acc.2, acc.2 + 1))
        (map₀, offset)).1
      (∀ k, k ∉ l → res[k]? = map₀[k]?) ∧
        (∀ idx (hidx : idx < l.length), res[l[idx]]? = some (offset + idx))
  | [], map₀, offset, _ => by
      refine ⟨fun _ _ => rfl, fun idx hidx => by simp at hidx⟩
  | hd :: tl, map₀, offset, hnodup => by
      rw [List.nodup_cons] at hnodup
      obtain ⟨h_out, h_in⟩ := foldl_insert_index_getElem? tl (map₀.insert hd offset) (offset + 1) hnodup.2
      refine ⟨?_, ?_⟩
      · intro k hk
        have hkhd : (hd == k) = false := beq_eq_false_iff_ne.mpr fun h => hk (h ▸ .head _)
        have hktl : k ∉ tl := fun h => hk (.tail _ h)
        dsimp only [List.foldl_cons]
        rw [h_out k hktl, Std.HashMap.getElem?_insert, hkhd]
        rfl
      · intro idx hidx
        cases idx with
        | zero =>
            dsimp only [List.foldl_cons, List.getElem_cons_zero]
            rw [h_out hd hnodup.1, Std.HashMap.getElem?_insert]
            simp
        | succ idx' =>
            have hlt : idx' < tl.length := Nat.lt_of_succ_lt_succ hidx
            dsimp only [List.foldl_cons, List.getElem_cons_succ]
            rw [h_in idx' hlt]
            congr 1
            omega

theorem maskIndex_getElem? {ms : Array Mask} (hnodup : ms.toList.Nodup)
    {idx : ℕ} (hidx : idx < ms.size) :
    (maskIndex ms)[ms[idx]]? = some idx := by
  unfold maskIndex
  rw [← Array.foldl_toList]
  have h := (foldl_insert_index_getElem? ms.toList ∅ 0 hnodup).2 idx hidx
  simpa using h

theorem maskIndex_getD {ms : Array Mask} (hnodup : ms.toList.Nodup)
    {idx : ℕ} (hidx : idx < ms.size) :
    (maskIndex ms).getD ms[idx] 0 = idx := by
  rw [Std.HashMap.getD_eq_getD_getElem?, maskIndex_getElem? hnodup hidx]
  rfl

/-! ### Part 2: `sortedMasks`, `chain`, `flatMap` axes, and support-transfer sums -/

lemma sortedMasks_parts {ms : Array Mask} (h : sortedMasks ms = true) :
    (∀ i (hi : i + 1 < ms.size), ms[i]'(Nat.lt_of_succ_lt hi) < ms[i + 1]'hi) ∧
      0 < ms.size ∧ ms[0]? = some 0 ∧ ms[ms.size - 1]? = some full := by
  unfold sortedMasks at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h12, hback⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hall, h0⟩
  have h0_eq : ms[0]? = some 0 := beq_iff_eq.mp h0
  have hback_eq : ms[ms.size - 1]? = some full := by
    rw [← Array.back?_eq_getElem?]
    exact beq_iff_eq.mp hback
  have hpos : 0 < ms.size := by
    by_contra hle
    have hsz : ms.size = 0 := by omega
    simp [hsz] at h0_eq
  refine ⟨?_, hpos, h0_eq, hback_eq⟩
  intro i hi
  have hmem : i ∈ List.range (ms.size - 1) := List.mem_range.mpr (by omega)
  have hlt := of_decide_eq_true (List.all_eq_true.mp hall i hmem)
  have hi0 : i < ms.size := Nat.lt_of_succ_lt hi
  rwa [getElem!_pos ms i hi0, getElem!_pos ms (i + 1) hi] at hlt

lemma sortedMasks_strictMono {ms : Array Mask} (h : sortedMasks ms = true) :
    ∀ {i j : ℕ} (hij : i < j) (hj : j < ms.size), ms[i]'(lt_trans hij hj) < ms[j]'hj := by
  obtain ⟨hstep, _, _, _⟩ := sortedMasks_parts h
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j' ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact lt_trans (ih hlt (Nat.lt_of_succ_lt hj)) (hstep j' hj)
      · exact hstep i hj

lemma sortedMasks_nodup {ms : Array Mask} (h : sortedMasks ms = true) :
    ms.toList.Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hj
  have hj' : j < ms.size := hj
  have hi' : i < ms.size := lt_trans hij hj'
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj']
  intro heq
  have hlt := sortedMasks_strictMono h hij hj'
  have hval : ms[i] = ms[j] := Option.some.inj heq
  exact Nat.lt_irrefl _ (hval ▸ hlt)

lemma sortedMasks_zero_mem {ms : Array Mask} (h : sortedMasks ms = true) :
    0 < ms.size ∧ ms[0]'(sortedMasks_parts h).2.1 = 0 ∧ (0 : Mask) ∈ ms.toList := by
  obtain ⟨_, hpos, h0, _⟩ := sortedMasks_parts h
  rw [Array.getElem?_eq_getElem hpos] at h0
  have hm0 : ms[0] = 0 := Option.some.inj h0
  exact ⟨hpos, hm0, hm0 ▸ Array.getElem_mem_toList hpos⟩

lemma sortedMasks_full_last {ms : Array Mask} (h : sortedMasks ms = true) :
    ms[ms.size - 1]'(by have := (sortedMasks_parts h).2.1; omega) = full ∧ full ∈ ms.toList := by
  obtain ⟨_, hpos, _, hback⟩ := sortedMasks_parts h
  have hlast : ms.size - 1 < ms.size := by omega
  rw [Array.getElem?_eq_getElem hlast] at hback
  have hm : ms[ms.size - 1] = full := Option.some.inj hback
  exact ⟨hm, hm ▸ Array.getElem_mem_toList hlast⟩

private lemma list_filter_bne_full_init :
    ∀ (init_l : List Mask), (∀ c ∈ init_l, c < full) →
      (init_l ++ [full]).filter (· != full) = init_l
  | [], _ => by decide
  | hd :: tl, hlt => by
      have hhd : (hd != full) = true := bne_iff_ne.mpr (hlt hd (.head _)).ne
      simp [List.cons_append, hhd, list_filter_bne_full_init tl (fun c hc => hlt c (.tail _ hc))]

lemma sortedMasks_filter_ne_full {ms : Array Mask} (h : sortedMasks ms = true) :
    (ms.filter (· != full)).toList = ms.toList.take (ms.size - 1) := by
  obtain ⟨_, hpos, _, _⟩ := sortedMasks_parts h
  obtain ⟨hlast_eq, _⟩ := sortedMasks_full_last h
  have hsplit : ms.toList = ms.toList.take (ms.size - 1) ++ [full] := by
    have htd := (List.take_append_drop (ms.size - 1) ms.toList).symm
    have hdrop : ms.toList.drop (ms.size - 1) = [full] := by
      have hlen : ms.size - 1 < ms.toList.length := by simp; omega
      rw [List.drop_eq_getElem_cons hlen]
      have hdrop_end : ms.toList.drop (ms.size - 1 + 1) = [] := by
        rw [List.drop_eq_nil_iff]; simp; omega
      rw [hdrop_end]
      simpa using hlast_eq
    exact htd.trans (by rw [hdrop])
  rw [Array.toList_filter]
  conv_lhs => rw [hsplit]
  refine list_filter_bne_full_init _ fun c hc => ?_
  rw [List.mem_iff_getElem] at hc
  obtain ⟨idx, hidx, rfl⟩ := hc
  rw [List.getElem_take]
  have hidx_lt : idx < ms.size - 1 := by
    rw [List.length_take] at hidx
    omega
  have hlt := sortedMasks_strictMono h hidx_lt (by omega : ms.size - 1 < ms.size)
  simpa [hlast_eq] using hlt

lemma sortedMasks_ds_props {ms : Array Mask} (h : sortedMasks ms = true) :
    let ds := ms.filter (· != full)
    ds.size = ms.size - 1 ∧
      ds.toList.Nodup ∧
      (∀ idx (hidx : idx < ds.size),
        ds[idx] = ms[idx]'(by
          have hsz : ds.size = ms.size - 1 := by
            rw [← Array.length_toList, sortedMasks_filter_ne_full h, List.length_take]
            simp
          omega)) ∧
      (∀ c ∈ ds.toList, c ≠ full) := by
  intro ds
  have hflt := sortedMasks_filter_ne_full h
  have hsz : ds.size = ms.size - 1 := by
    rw [← Array.length_toList, hflt, List.length_take]
    simp
  refine ⟨hsz, ?_, ?_, ?_⟩
  · rw [hflt]
    exact (sortedMasks_nodup h).take
  · intro idx hidx
    have hlen_ds : ds.toList.length = ds.size := Array.length_toList
    have hidx_l : idx < ds.toList.length := by rw [hlen_ds]; exact hidx
    have h1 : ds[idx] = ds.toList[idx]'hidx_l := rfl
    have h2 : ds.toList[idx]'hidx_l =
        (ms.toList.take (ms.size - 1))[idx]'(by rw [← hflt]; exact hidx_l) := by
      congr 1
    rw [h1, h2, List.getElem_take]
    rfl
  · intro c hc
    rw [Array.toList_filter, List.mem_filter] at hc
    exact bne_iff_ne.mp hc.2

private lemma flatMap_replicate_ten_len (l : List Axis) :
    (l.flatMap (fun a => List.replicate 10 a)).length = l.length * 10 := by
  induction l with
  | nil => simp
  | cons _ tl ih => simp [List.flatMap_cons]; omega

lemma flatMap_replicate_ten_list :
    ∀ (l : List Axis) (j : ℕ) (hj : j < l.length * 10),
      (l.flatMap (fun a => List.replicate 10 a))[j]'(by rw [flatMap_replicate_ten_len]; exact hj) =
        l[j / 10]'(by omega)
  | [], j, hj => by simp at hj
  | hd :: tl, j, hj => by
      simp only [List.flatMap_cons]
      by_cases hj10 : j < 10
      · rw [List.getElem_append_left (by simp [hj10]), List.getElem_replicate]
        have hdiv : j / 10 = 0 := Nat.div_eq_of_lt hj10
        simp [hdiv]
      · have hge : 10 ≤ j := Nat.le_of_not_lt hj10
        rw [List.getElem_append_right (by simp [hge])]
        simp only [List.length_replicate]
        have hj' : j - 10 < tl.length * 10 := by simp at hj; omega
        rw [flatMap_replicate_ten_list tl (j - 10) hj']
        have hdiv : j / 10 = (j - 10) / 10 + 1 := by omega
        simp [hdiv]

lemma flatMap_replicate_ten_axes (arr : Array Mask) (mkAxis : Mask → Axis) :
    let axes := arr.flatMap (fun c => Array.replicate 10 (mkAxis c))
    axes.size = arr.size * 10 ∧
      ∀ j (hj : j < axes.size),
        axes[j] = mkAxis (arr[j / 10]'(by
          suffices axes.size = arr.size * 10 by omega
          rw [← Array.length_toList]
          have : axes.toList = (arr.toList.map mkAxis).flatMap (fun a => List.replicate 10 a) := by
            simp [axes, Array.toList_flatMap, List.flatMap_map]
          rw [this, flatMap_replicate_ten_len]
          simp)) := by
  intro axes
  have hlist : axes.toList = (arr.toList.map mkAxis).flatMap (fun a => List.replicate 10 a) := by
    simp [axes, Array.toList_flatMap, List.flatMap_map]
  have hsz : axes.size = arr.size * 10 := by
    rw [← Array.length_toList, hlist, flatMap_replicate_ten_len]
    simp
  refine ⟨hsz, fun j hj => ?_⟩
  have hlen_ax : axes.toList.length = axes.size := Array.length_toList
  have hj_l : j < axes.toList.length := by rw [hlen_ax]; exact hj
  have hj' : j < (arr.toList.map mkAxis).length * 10 := by simpa [hsz] using hj
  have h1 : axes[j] = axes.toList[j]'hj_l := rfl
  have h2 : axes.toList[j]'hj_l =
      ((arr.toList.map mkAxis).flatMap (fun a => List.replicate 10 a))[j]'(by rw [← hlist]; exact hj_l) := by
    congr 1
  rw [h1, h2, flatMap_replicate_ten_list (arr.toList.map mkAxis) j hj', List.getElem_map]
  rfl

private lemma shift_one_testBit :
    ∀ e < 10, ∀ k < 10, ((1 <<< e).testBit k) = (e == k) := by
  decide

private lemma zero_testBit : ∀ k < 10, hasEdge 0 k = false := by
  decide

private lemma full_testBit : ∀ k < 10, hasEdge full k = true := by
  decide

private def chainInner (q : RankOrder) (level : ℕ) (c : Mask) : Mask :=
  (List.range 10).foldl (fun acc e => if q[e]! == level then acc ||| (1 <<< e) else acc) c

private def chainOuter (q : RankOrder) (n : ℕ) : Array Mask × Mask :=
  (List.range n).foldl
    (fun (st : Array Mask × Mask) level =>
      let c' := chainInner q level st.2
      (st.1.push c', c'))
    (#[0], 0)

private lemma chainOuter_succ (q : RankOrder) (n : ℕ) :
    chainOuter q (n + 1) =
      let prev := chainOuter q n
      let c' := chainInner q n prev.2
      (prev.1.push c', c') := by
  simp [chainOuter, List.range_succ, List.foldl_append]

private lemma chainOuter_size (q : RankOrder) (n : ℕ) :
    (chainOuter q n).1.size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n' ih =>
      rw [chainOuter_succ]
      simp [Array.size_push, ih]

private lemma chainInner_testBit (q : RankOrder) (level : ℕ) (c : Mask) {k : ℕ} (hk : k < 10) :
    hasEdge (chainInner q level c) k = (hasEdge c k || (q[k]! == level)) := by
  have hsub : ∀ (l : List ℕ) (acc : Mask), (∀ e ∈ l, e < 10) →
      hasEdge (l.foldl (fun a e => if q[e]! == level then a ||| (1 <<< e) else a) acc) k =
        (hasEdge acc k || l.any (fun e => (q[e]! == level) && (e == k))) := by
    intro l acc hl
    induction l generalizing acc with
    | nil => simp
    | cons hd tl ih =>
        have hhd : hd < 10 := hl hd (.head _)
        have htl : ∀ e ∈ tl, e < 10 := fun e he => hl e (.tail _ he)
        dsimp only [List.foldl_cons, List.any_cons]
        by_cases hq : (q[hd]! == level) = true
        · simp only [hq, ↓reduceIte, Bool.true_and]
          rw [ih (acc ||| (1 <<< hd)) htl]
          unfold hasEdge
          rw [Nat.testBit_or, shift_one_testBit hd hhd k hk]
          cases acc.testBit k <;> cases (hd == k) <;> simp
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]
          exact ih acc htl
  unfold chainInner
  rw [hsub (List.range 10) c (fun e he => List.mem_range.mp he)]
  have hany : (List.range 10).any (fun e => (q[e]! == level) && (e == k)) = (q[k]! == level) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨e, _, hqe, rfl⟩
      exact hqe
    · intro hqk
      exact ⟨k, hk, hqk, rfl⟩
  rw [hany]

private lemma chain_outer_spec (q : RankOrder) (n : ℕ) :
    (chainOuter q n).1[0]'(by rw [chainOuter_size]; omega) = 0 ∧
      (∀ k < 10, hasEdge (chainOuter q n).2 k = decide (q[k]! < n)) ∧
      (∀ r (hr : r < n), ∀ k < 10,
        hasEdge ((chainOuter q n).1[r + 1]'(by rw [chainOuter_size]; omega)) k =
          decide (q[k]! ≤ r)) := by
  induction n with
  | zero =>
      refine ⟨rfl, ?_, fun r hr => by omega⟩
      intro k hk
      simp [chainOuter, zero_testBit k hk]
  | succ n' ih =>
      obtain ⟨h0, hlast, hprev⟩ := ih
      have hsz_prev := chainOuter_size q n'
      simp only [chainOuter_succ]
      refine ⟨?_, ?_, ?_⟩
      · rw [Array.getElem_push_lt (by omega)]
        exact h0
      · intro k hk
        rw [chainInner_testBit q n' (chainOuter q n').2 hk, hlast k hk]
        by_cases hlt : q[k]! < n'
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · by_cases heq : q[k]! = n'
          · simp [heq]
          · have hgt : ¬ q[k]! < n' + 1 := by omega
            simp [hlt, heq, hgt]
      · intro r hr k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · rw [Array.getElem_push_lt (by omega)]
          exact hprev r hlt k hk
        · have hidx_eq : r + 1 = (chainOuter q r).1.size := (chainOuter_size q r).symm
          simp only [hidx_eq, Array.getElem_push_eq]
          rw [chainInner_testBit q r (chainOuter q r).2 hk, hlast k hk]
          by_cases hlt' : q[k]! < r
          · simp [hlt', Nat.le_of_lt hlt']
          · by_cases heq : q[k]! = r
            · simp [heq]
            · have hnle : ¬ q[k]! ≤ r := by omega
              simp [hlt', heq, hnle]

lemma chain_eq_outer (q : RankOrder) :
    chain q = (chainOuter q (q.foldl max 0 + 1)).1 := by
  unfold chain chainOuter
  let m := q.foldl max 0
  have hinner : ∀ level c,
      Id.run (forIn [:10] c fun e acc =>
        if (q[e]! == level) = true then pure (ForInStep.yield (acc ||| (1 <<< e)))
        else pure (ForInStep.yield acc)) = chainInner q level c := by
    intro level c
    have heq : (fun (e : ℕ) (acc : Mask) =>
        if (q[e]! == level) = true then (pure (ForInStep.yield (acc ||| (1 <<< e))) : Id _)
        else pure (ForInStep.yield acc)) =
      (fun e acc => pure (ForInStep.yield (if q[e]! == level then acc ||| (1 <<< e) else acc))) := by
      funext e acc
      by_cases h : (q[e]! == level) = true <;> simp [h]
    rw [heq, forIn_range_yield]
    rfl
  change (Id.run (forIn [:m + 1] (#[0], 0) fun level st =>
      let c := Id.run (forIn [:10] st.2 fun e acc =>
        if (q[e]! == level) = true then pure (ForInStep.yield (acc ||| (1 <<< e)))
        else pure (ForInStep.yield acc))
      pure (ForInStep.yield (st.1.push c, c)))).1 = _
  simp_rw [hinner]
  rw [forIn_range_yield]

lemma chain_spec (q : RankOrder) :
    let m := q.foldl max 0
    (chain q).size = m + 2 ∧
      (chain q)[0]'(by rw [chain_eq_outer, chainOuter_size]; omega) = 0 ∧
      (∀ r (hr : r < m + 1), ∀ k < 10,
        hasEdge ((chain q)[r + 1]'(by rw [chain_eq_outer, chainOuter_size]; omega)) k =
          decide (q[k]! ≤ r)) := by
  intro m
  obtain ⟨h0, _, hprev⟩ := chain_outer_spec q (m + 1)
  refine ⟨?_, ?_, ?_⟩
  · rw [chain_eq_outer, chainOuter_size]
  · simp only [chain_eq_outer]; exact h0
  · intro r hr k hk
    simp only [chain_eq_outer]
    exact hprev r hr k hk

/-- Every pair of masks in `chain q` is nested (`subset c d || subset d c`). Reused directly by `B08`. -/
theorem chain_nested (q : RankOrder) {c d : Mask}
    (hc : c ∈ (chain q).toList) (hd : d ∈ (chain q).toList) :
    (subset c d || subset d c) = true := by
  have hhigh_inner : ∀ level (a : Mask), (∀ k ≥ 10, a.testBit k = false) →
      ∀ k ≥ 10, (chainInner q level a).testBit k = false := by
    intro level a ha k hk
    unfold chainInner
    have hfold : ∀ (l : List ℕ) (acc : Mask), (∀ e ∈ l, e < 10) → (∀ k ≥ 10, acc.testBit k = false) →
        ∀ k ≥ 10, (l.foldl (fun x e => if q[e]! == level then x ||| (1 <<< e) else x) acc).testBit k = false := by
      intro l acc hl hacc
      induction l generalizing acc with
      | nil => exact hacc
      | cons hd tl ih =>
          have hhd : hd < 10 := hl hd (.head _)
          dsimp only [List.foldl_cons]
          by_cases hq : (q[hd]! == level) = true
          · simp only [hq, ↓reduceIte]
            refine ih (acc ||| (1 <<< hd)) (fun e he => hl e (.tail _ he)) fun k' hk' => ?_
            rw [Nat.testBit_or, hacc k' hk', Bool.false_or]
            have h2 : (1 <<< hd) < 2 ^ k' := by
              calc 1 <<< hd = 2 ^ hd := by simp [Nat.shiftLeft_eq]
                _ < 2 ^ 10 := Nat.pow_lt_pow_right (by decide) hhd
                _ ≤ 2 ^ k' := Nat.pow_le_pow_right (by decide) hk'
            exact Nat.testBit_lt_two_pow h2
          · simp only [hq, Bool.false_eq_true, ↓reduceIte]
            exact ih acc (fun e he => hl e (.tail _ he)) hacc
    exact hfold (List.range 10) a (fun e he => List.mem_range.mp he) ha k hk
  have hhigh_outer : ∀ n,
      (∀ x ∈ (chainOuter q n).1.toList, ∀ k ≥ 10, x.testBit k = false) ∧
        (∀ k ≥ 10, (chainOuter q n).2.testBit k = false) := by
    intro n
    induction n with
    | zero => simp [chainOuter]
    | succ n' ih =>
        rw [chainOuter_succ]
        simp only [Array.toList_push]
        have hc' := hhigh_inner n' _ ih.2
        refine ⟨fun x hx => ?_, hc'⟩
        rcases List.mem_append.mp hx with h1 | h2
        · exact ih.1 x h1
        · simp only [List.mem_singleton] at h2
          exact h2 ▸ hc'
  have hhigh_chain : ∀ x ∈ (chain q).toList, ∀ k ≥ 10, x.testBit k = false := by
    rw [chain_eq_outer]
    exact (hhigh_outer (q.foldl max 0 + 1)).1
  obtain ⟨hsz, h0, hbits⟩ := chain_spec q
  have hlen_c : (chain q).toList.length = (chain q).size := Array.length_toList
  rw [List.mem_iff_getElem] at hc hd
  obtain ⟨i, hi_l, rfl⟩ := hc
  obtain ⟨j, hj_l, rfl⟩ := hd
  have hi : i < (chain q).size := by rw [← hlen_c]; exact hi_l
  have hj : j < (chain q).size := by rw [← hlen_c]; exact hj_l
  have hsub_le : ∀ u v (hu : u < (chain q).size) (hv : v < (chain q).size),
      u ≤ v → subset ((chain q)[u]) ((chain q)[v]) = true := by
    intro u v hu hv huv
    unfold subset
    rw [beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 10
    · cases u with
      | zero =>
          have hzero : (chain q)[0] = 0 := h0
          simp [hzero]
      | succ u' =>
          cases v with
          | zero => omega
          | succ v' =>
              have hu' : u' < q.foldl max 0 + 1 := by omega
              have hv' : v' < q.foldl max 0 + 1 := by omega
              have hbu := hbits u' hu' k hk
              have hbv := hbits v' hv' k hk
              unfold hasEdge at hbu hbv
              rw [hbu, hbv]
              by_cases hqu : q[k]! ≤ u'
              · have hqv : q[k]! ≤ v' := le_trans hqu (by omega)
                simp [hqu, hqv]
              · simp [hqu]
    · have hk10 : k ≥ 10 := by omega
      have hcu := hhigh_chain ((chain q)[u]) (Array.getElem_mem_toList hu) k hk10
      simp [hcu]
  change (subset ((chain q)[i]) ((chain q)[j]) || subset ((chain q)[j]) ((chain q)[i])) = true
  rcases le_total i j with hij | hji
  · have h1 := hsub_le i j hi hj hij
    simpa using Or.inl h1
  · have h2 := hsub_le j i hj hi hji
    simpa using Or.inr h2

lemma validRank_parts {q : RankOrder} (hv : validRank q = true) :
    q.size = 10 ∧ (∀ e < 10, q[e]! < 10) ∧ sortedMasks (chain q) = true := by
  unfold validRank at hv
  rcases Bool.and_eq_true_iff.mp hv with ⟨h12, hsm⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hsz, hall⟩
  have hsz_eq : q.size = 10 := beq_iff_eq.mp hsz
  refine ⟨hsz_eq, ?_, hsm⟩
  intro e he
  have he_sz : e < q.size := hsz_eq ▸ he
  rw [getElem!_pos q e he_sz]
  exact of_decide_eq_true (Array.all_eq_true.mp hall e he_sz)

lemma validRank_exists_min_edge {q : RankOrder} (hv : validRank q = true) :
    ∃ e_min < 10, q[e_min]! = 0 ∧
      ∀ c ∈ (chain q).toList, hasEdge c e_min = decide (c ≠ 0) := by
  obtain ⟨_, _, hsm⟩ := validRank_parts hv
  obtain ⟨hsz, h0, hbits⟩ := chain_spec q
  have h1lt : 1 < (chain q).size := by omega
  have hpos1 : (chain q)[0] < (chain q)[1] := sortedMasks_strictMono hsm (by decide : 0 < 1) h1lt
  rw [h0] at hpos1
  have hex : ∃ e < 10, q[e]! = 0 := by
    by_contra hall_ne
    push Not at hall_ne
    have h_all_false : ∀ k < 10, hasEdge ((chain q)[1]) k = false := by
      intro k hk
      rw [hbits 0 (by omega) k hk]
      have hne := hall_ne k hk
      simp [hne]
    have h_high : ∀ k ≥ 10, ((chain q)[1]).testBit k = false := by
      have honly : ∀ n,
          (chainOuter q (n + 1)).1[1]'(by rw [chainOuter_size]; omega) = chainInner q 0 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ n' ih =>
            have hlt1 : 1 < (chainOuter q (n' + 1)).1.size := by rw [chainOuter_size]; omega
            have hstep := chainOuter_succ q (n' + 1)
            dsimp only at hstep
            simp only [hstep]
            rw [Array.getElem_push_lt hlt1]
            exact ih
      have hc1 : (chain q)[1] = chainInner q 0 0 := by
        simp only [chain_eq_outer]
        exact honly (q.foldl max 0)
      rw [hc1]
      have hczero : chainInner q 0 0 = 0 := by
        unfold chainInner
        have hfold : ∀ l : List ℕ, (∀ e ∈ l, e < 10) →
            l.foldl (fun acc e => if q[e]! == 0 then acc ||| (1 <<< e) else acc) 0 = 0 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons hd tl ih =>
              have hne : (q[hd]! == 0) = false := beq_eq_false_iff_ne.mpr (hall_ne hd (hl hd (.head _)))
              simp only [List.foldl_cons, hne, Bool.false_eq_true, ↓reduceIte]
              exact ih (fun e he => hl e (.tail _ he))
        exact hfold (List.range 10) (fun e he => List.mem_range.mp he)
      simp [hczero]
    have heq0 : (chain q)[1] = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < 10
      · simpa [hasEdge] using h_all_false k hk
      · simpa using h_high k (by omega)
    exact absurd heq0 hpos1.ne'
  obtain ⟨e_min, he_min, hq0⟩ := hex
  refine ⟨e_min, he_min, hq0, ?_⟩
  intro c hc
  have hlen_c : (chain q).toList.length = (chain q).size := Array.length_toList
  rw [List.mem_iff_getElem] at hc
  obtain ⟨idx, hidx_l, rfl⟩ := hc
  have hidx : idx < (chain q).size := by rw [← hlen_c]; exact hidx_l
  change hasEdge ((chain q)[idx]) e_min = decide ((chain q)[idx] ≠ 0)
  cases idx with
  | zero =>
      simp [h0, zero_testBit e_min he_min]
  | succ r =>
      have hr : r < q.foldl max 0 + 1 := by omega
      have hpos_r : (chain q)[0] < (chain q)[r + 1] :=
        sortedMasks_strictMono hsm (by omega : 0 < r + 1) hidx
      rw [h0] at hpos_r
      rw [hbits r hr e_min he_min]
      simp [hq0, hpos_r.ne']

private lemma list_foldl_max_spec :
    ∀ (l : List ℕ) (acc : ℕ),
      (acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc) ∧
        (l.foldl max acc = acc ∨ ∃ x ∈ l, l.foldl max acc = x)
  | [], acc => ⟨⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩, Or.inl rfl⟩
  | hd :: tl, acc => by
      obtain ⟨⟨hacc_le, htl_le⟩, hor⟩ := list_foldl_max_spec tl (max acc hd)
      refine ⟨⟨le_trans (le_max_left _ _) hacc_le, ?_⟩, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact le_trans (le_max_right _ _) hacc_le
        · exact htl_le x hxtl
      · dsimp only [List.foldl_cons]
        rcases hor with heq | ⟨x, hx, heq⟩
        · rw [heq]
          rcases max_choice acc hd with hm | hm
          · exact Or.inl hm
          · exact Or.inr ⟨hd, .head _, hm⟩
        · exact Or.inr ⟨x, .tail _ hx, heq⟩

lemma validRank_exists_max_edge {q : RankOrder} (hv : validRank q = true) :
    ∃ e_max < 10, q[e_max]! = q.foldl max 0 ∧
      (∀ e < 10, q[e]! ≤ q[e_max]!) ∧
      (∀ c ∈ (chain q).toList, hasEdge c e_max = decide (c = full)) := by
  obtain ⟨hsz_q, _, hsm⟩ := validRank_parts hv
  let m := q.foldl max 0
  have hm_eq : m = q.toList.foldl max 0 := by
    dsimp [m]
    rw [← Array.foldl_toList]
  obtain ⟨⟨_, hall_le⟩, hor⟩ := list_foldl_max_spec q.toList 0
  have hex_max : ∃ e_max < 10, q[e_max]! = m := by
    rcases hor with hm0 | ⟨x, hx, hmx⟩
    · refine ⟨0, by decide, ?_⟩
      have h0_mem : q[0]'(by omega) ∈ q.toList := Array.getElem_mem_toList (by omega)
      have hle0 := hall_le _ h0_mem
      rw [hm0] at hle0
      rw [getElem!_pos q 0 (by omega), hm_eq, hm0]
      omega
    · rw [List.mem_iff_getElem] at hx
      obtain ⟨e, he, rfl⟩ := hx
      have he10 : e < 10 := by simpa [hsz_q] using he
      refine ⟨e, he10, ?_⟩
      rw [getElem!_pos q e (by omega), hm_eq, hmx]
      rfl
  obtain ⟨e_max, he_max, hqm⟩ := hex_max
  have hall_le_max : ∀ e < 10, q[e]! ≤ q[e_max]! := by
    intro e he
    rw [hqm, hm_eq, getElem!_pos q e (by omega)]
    exact hall_le _ (Array.getElem_mem_toList (by omega))
  obtain ⟨hsz_c, h0_c, hbits⟩ := chain_spec q
  obtain ⟨hlast_full, _⟩ := sortedMasks_full_last hsm
  refine ⟨e_max, he_max, hqm, hall_le_max, ?_⟩
  intro c hc
  have hlen_c : (chain q).toList.length = (chain q).size := Array.length_toList
  rw [List.mem_iff_getElem] at hc
  obtain ⟨idx, hidx_l, rfl⟩ := hc
  have hidx : idx < (chain q).size := by rw [← hlen_c]; exact hidx_l
  change hasEdge ((chain q)[idx]) e_max = decide ((chain q)[idx] = full)
  have hlast_idx : (chain q).size - 1 = m + 1 := by omega
  by_cases hidx_last : idx = m + 1
  · subst hidx_last
    have h_is_full : (chain q)[m + 1] = full := by simpa [hlast_idx] using hlast_full
    simp [h_is_full, full_testBit e_max he_max]
  · have hlt_last : idx < m + 1 := by omega
    have hlt_val : (chain q)[idx] < (chain q)[m + 1]'(by omega) :=
      sortedMasks_strictMono hsm hlt_last (by omega)
    have hne_full : (chain q)[idx] ≠ full := by
      have h_is_full : (chain q)[m + 1]'(by omega) = full := by simpa [hlast_idx] using hlast_full
      rw [← h_is_full]
      exact hlt_val.ne
    cases idx with
    | zero =>
        simp [h0_c, zero_testBit e_max he_max, show (0 : Mask) ≠ full by decide]
    | succ r =>
        have hr_lt_m : r < m := by omega
        rw [hbits r (by omega) e_max he_max]
        have hnle : ¬ q[e_max]! ≤ r := by omega
        simp [hnle, hne_full]

private lemma nodup_map_sum_eq_toFinset :
    ∀ (l : List Mask), l.Nodup → ∀ (w : Mask → ℝ), (l.map w).sum = ∑ c ∈ l.toFinset, w c
  | [], _, _ => by simp
  | hd :: tl, hnl, w => by
      rw [List.nodup_cons] at hnl
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (List.mem_toFinset.not.mpr hnl.1),
          nodup_map_sum_eq_toFinset tl hnl.2 w]

/-- Transferring a weighted sum between a `Nodup` superset list (`ms` or `ds`) and `(chain q)`
whenever the weight vanishes outside `(chain q)`. Shared by `B04` and `B08`. -/
theorem nodup_filter_sum_eq_of_support {l₁ l₂ : List Mask} (hn₁ : l₁.Nodup) (hn₂ : l₂.Nodup)
    (w : Mask → ℝ) (p : Mask → Bool)
    (hsupp₁ : ∀ c ∈ l₁, w c ≠ 0 → c ∈ l₂)
    (hsupp₂ : ∀ c ∈ l₂, w c ≠ 0 → c ∈ l₁) :
    ((l₁.filter p).map w).sum = ((l₂.filter p).map w).sum := by
  rw [nodup_map_sum_eq_toFinset _ (hn₁.filter p) w,
      nodup_map_sum_eq_toFinset _ (hn₂.filter p) w]
  let S : Finset Mask := (l₁.filter p).toFinset ∩ (l₂.filter p).toFinset
  have h1 : ∑ c ∈ (l₁.filter p).toFinset, w c = ∑ c ∈ S, w c := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun c hc hnotS => ?_
    have hc_flt : c ∈ l₁ ∧ p c = true := List.mem_filter.mp (List.mem_toFinset.mp hc)
    by_contra hne
    have hc2 : c ∈ (l₂.filter p).toFinset :=
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hsupp₁ c hc_flt.1 hne, hc_flt.2⟩)
    exact hnotS (Finset.mem_inter.mpr ⟨hc, hc2⟩)
  have h2 : ∑ c ∈ (l₂.filter p).toFinset, w c = ∑ c ∈ S, w c := by
    symm
    refine Finset.sum_subset Finset.inter_subset_right fun c hc hnotS => ?_
    have hc_flt : c ∈ l₂ ∧ p c = true := List.mem_filter.mp (List.mem_toFinset.mp hc)
    by_contra hne
    have hc1 : c ∈ (l₁.filter p).toFinset :=
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hsupp₂ c hc_flt.1 hne, hc_flt.2⟩)
    exact hnotS (Finset.mem_inter.mpr ⟨hc1, hc⟩)
  exact h1.trans h2.symm

/-! ### Part 3: Plücker coordinates on `Edge`, `PrefixData` identities, and `distanceRows` -/

def edgeVert1 (e : Edge) : Vertex := ⟨edges[e]!.1 % 5, by omega⟩
def edgeVert2 (e : Edge) : Vertex := ⟨edges[e]!.2 % 5, by omega⟩

lemma edgeVert_lt : ∀ e < 10, edgeVert1 e < edgeVert2 e := by
  decide

lemma edge_lt_ten : ∀ i < 5, ∀ j < 5, i ≠ j → edge i j < 10 := by
  decide

lemma edge_of_lt_verts : ∀ e < 10, edge (edgeVert1 e).val (edgeVert2 e).val = e := by
  decide

lemma edgeInner_eq_ip {X : Config} {e : Edge} (_he : e < 10) :
    edgeInner X e = ip X (edgeVert1 e) (edgeVert2 e) := rfl

lemma ip_eq_edgeInner {X : Config} (i j : Vertex) (hne : i ≠ j) :
    ip X i j = edgeInner X (edge i.val j.val) := by
  have hsym : ∀ u v : Vertex, ip X u v = ip X v u := fun u v => by
    simp [ip, dot, mul_comm]
  have htable : ∀ i j : Vertex, i ≠ j →
      (edgeVert1 (edge i.val j.val) = i ∧ edgeVert2 (edge i.val j.val) = j) ∨
        (edgeVert1 (edge i.val j.val) = j ∧ edgeVert2 (edge i.val j.val) = i) := by
    decide
  rcases htable i j hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · unfold edgeInner
    change ip X i j = ip X (edgeVert1 (edge i.val j.val)) (edgeVert2 (edge i.val j.val))
    rw [h1, h2]
  · unfold edgeInner
    change ip X i j = ip X (edgeVert1 (edge i.val j.val)) (edgeVert2 (edge i.val j.val))
    rw [h1, h2, hsym]

def edgePlucker {f : ℝ → ℝ} {X : Config} (d : StressData f X) (e : Edge) : ℝ :=
  if e < 10 then plucker d (edgeVert1 e) (edgeVert2 e) else 0

lemma edgePlucker_pos {f : ℝ → ℝ} {X : Config} (gd : OrderedGaleData f X) {e : Edge} (he : e < 10) :
    0 < edgePlucker gd.data e := by
  unfold edgePlucker
  rw [ite_eq_left he]
  exact gd.positive (edgeVert1 e) (edgeVert2 e) (edgeVert_lt e he)

lemma edgePlucker_lt {f : ℝ → ℝ} {X : Config} (d : StressData f X) {i j : Vertex} (hij : i < j) :
    edgePlucker d (edge i.val j.val) = plucker d i j := by
  have htable : ∀ i j : Vertex, i < j →
      edge i.val j.val < 10 ∧
        edgeVert1 (edge i.val j.val) = i ∧ edgeVert2 (edge i.val j.val) = j := by
    decide
  obtain ⟨hlt, h1, h2⟩ := htable i j hij
  unfold edgePlucker
  rw [ite_eq_left hlt, h1, h2]

lemma sign_mul_edgePlucker {f : ℝ → ℝ} {X : Config} (d : StressData f X)
    {i j : Vertex} (hne : i ≠ j) :
    ((sign i.val j.val : ℤ) : ℝ) * edgePlucker d (edge i.val j.val) = plucker d i j := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hs : sign i.val j.val = 1 := by simp [sign, show i.val < j.val from hij]
    rw [hs, edgePlucker_lt d hij]
    simp
  · have hs : sign i.val j.val = -1 := by
      have : ¬ i.val < j.val := not_lt.mpr (le_of_lt hji)
      simp [sign, this]
    have hed : edge i.val j.val = edge j.val i.val := by
      revert i j hji; decide
    rw [hs, hed, edgePlucker_lt d hji]
    unfold plucker
    push_cast
    ring

/-- Maximum edge inner product is nonnegative for any configuration carrying `StressData`. -/
lemma max_edgeInner_nonneg {f : ℝ → ℝ} {X : Config} (d : StressData f X) :
    ∃ e₀ < 10, 0 ≤ edgeInner X e₀ := by
  let ξp : Vertex → ℝ := fun i => max (d.ξ i) 0
  let ξm : Vertex → ℝ := fun i => max (-d.ξ i) 0
  have h_nn_p : ∀ i, 0 ≤ ξp i := fun i => le_max_right _ _
  have h_nn_m : ∀ i, 0 ≤ ξm i := fun i => le_max_right _ _
  have h_orth : ∀ i, ξp i * ξm i = 0 := by
    intro i
    dsimp [ξp, ξm]
    rcases le_total (d.ξ i) 0 with hle | hge
    · rw [max_eq_right hle, zero_mul]
    · rw [max_eq_right (neg_nonpos.mpr hge), mul_zero]
  have h_decomp : ∀ i, d.ξ i = ξp i - ξm i := by
    intro i
    dsimp [ξp, ξm]
    rcases le_total (d.ξ i) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
  have hv_eq : (∑ i, ξp i • X i) = ∑ j, ξm j • X j := by
    have hk := d.xiKernel
    unfold weightedSum at hk
    have hsub : (∑ i, ξp i • X i) - (∑ i, ξm i • X i) = ∑ i, d.ξ i • X i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h_decomp i, sub_smul]
    funext coord
    have h0 := congrFun (hsub.trans hk) coord
    simp only [Pi.sub_apply, Pi.zero_apply] at h0
    linarith
  let v : Point := ∑ i, ξp i • X i
  have hvv_nonneg : 0 ≤ dot v v := by
    unfold dot
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg (v k)
  have hvv_expand : dot v v = ∑ i, ∑ j, ξp i * ξm j * ip X i j := by
    have hv2 : dot v v = dot (∑ i, ξp i • X i) (∑ j, ξm j • X j) := by
      dsimp [v]
      rw [← hv_eq]
    rw [hv2]
    unfold ip
    unfold dot
    simp only [Fin.sum_univ_three, Fin.sum_univ_five, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hex_nz : ∃ k : Vertex, d.ξ k ≠ 0 := by
    by_contra hall0
    push Not at hall0
    exact d.xiNonzero (funext hall0)
  obtain ⟨k₀, hk₀⟩ := hex_nz
  have hex_pos_neg : (∃ i, 0 < d.ξ i) ∧ (∃ j, d.ξ j < 0) := by
    rcases lt_or_gt_of_ne hk₀ with hneg | hpos
    · refine ⟨?_, ⟨k₀, hneg⟩⟩
      by_contra hno_pos
      push Not at hno_pos
      have hsum_neg : ∑ i, d.ξ i < 0 :=
        (Finset.sum_lt_sum (fun i _ => hno_pos i) ⟨k₀, Finset.mem_univ k₀, hneg⟩).trans_eq (by simp)
      linarith [d.xiSum]
    · refine ⟨⟨k₀, hpos⟩, ?_⟩
      by_contra hno_neg
      push Not at hno_neg
      have hsum_pos : 0 < ∑ i, d.ξ i :=
        Finset.sum_pos' (fun i _ => hno_neg i) ⟨k₀, Finset.mem_univ k₀, hpos⟩
      linarith [d.xiSum]
  obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hex_pos_neg
  have hi₀_p : 0 < ξp i₀ := lt_max_of_lt_left hi₀
  have hj₀_m : 0 < ξm j₀ := lt_max_of_lt_left (neg_pos.mpr hj₀)
  by_contra h_all_neg
  push Not at h_all_neg
  have hterm_nonpos : ∀ i j : Vertex, ξp i * ξm j * ip X i j ≤ 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [h_orth i, zero_mul]
    · have hlt0 : ip X i j < 0 := by
        rw [ip_eq_edgeInner i j hij]
        exact h_all_neg (edge i.val j.val) (edge_lt_ten i.val i.isLt j.val j.isLt (Fin.val_ne_of_ne hij))
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (h_nn_p i) (h_nn_m j)) hlt0.le
  have hterm_strict : ξp i₀ * ξm j₀ * ip X i₀ j₀ < 0 := by
    have hij₀ : i₀ ≠ j₀ := fun heq => by linarith [heq ▸ hi₀, hj₀]
    have hlt0 : ip X i₀ j₀ < 0 := by
      rw [ip_eq_edgeInner i₀ j₀ hij₀]
      exact h_all_neg (edge i₀.val j₀.val) (edge_lt_ten i₀.val i₀.isLt j₀.val j₀.isLt (Fin.val_ne_of_ne hij₀))
    exact mul_neg_of_pos_of_neg (mul_pos hi₀_p hj₀_m) hlt0
  have hinner_neg : ∑ j, ξp i₀ * ξm j * ip X i₀ j < 0 :=
    (Finset.sum_lt_sum (fun j _ => hterm_nonpos i₀ j) ⟨j₀, Finset.mem_univ j₀, hterm_strict⟩).trans_eq (by simp)
  have hsum_neg : ∑ i, ∑ j, ξp i * ξm j * ip X i j < 0 :=
    (Finset.sum_lt_sum (fun i _ => Finset.sum_nonpos fun j _ => hterm_nonpos i j)
      ⟨i₀, Finset.mem_univ i₀, hinner_neg⟩).trans_eq (by simp)
  linarith [hvv_nonneg, hvv_expand]

/-- Key relations connecting `PrefixData` increments `h` to minimum/maximum inner products.
Shared by `B04` and `B08` (including `B08`'s strict contact slack). -/
theorem prefix_h_full_eq {g : ℝ → ℝ} {X : Config} {q : RankOrder}
    (pd : PrefixData g X q) (hreal : Realizes X q) (hv : validRank q = true) :
    ∃ e_max < 10,
      pd.h full = pd.h 0 - edgeInner X e_max ∧
        ∀ e < 10, edgeInner X e ≤ edgeInner X e_max := by
  obtain ⟨e_max, he_max, _, hall_le, h_edge_max⟩ := validRank_exists_max_edge hv
  refine ⟨e_max, he_max, ?_, ?_⟩
  · have hgram := pd.gram (edgeVert1 e_max) (edgeVert2 e_max)
    have hne : edgeVert1 e_max ≠ edgeVert2 e_max := (edgeVert_lt e_max he_max).ne
    rw [ite_eq_right hne, edge_of_lt_verts e_max he_max] at hgram
    obtain ⟨_, _, hsm⟩ := validRank_parts hv
    have hnodup := sortedMasks_nodup hsm
    obtain ⟨_, hfull_mem⟩ := sortedMasks_full_last hsm
    have hsum_full : (((chain q).toList.filter fun c => hasEdge c e_max).map pd.h).sum = pd.h full := by
      have hflt_eq : ((chain q).toList.filter fun c => hasEdge c e_max).toFinset = {full} := by
        ext c
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hc, hedge⟩
          rw [h_edge_max c hc, decide_eq_true_eq] at hedge
          exact hedge
        · rintro rfl
          exact ⟨hfull_mem, by rw [h_edge_max full hfull_mem]; decide⟩
      rw [nodup_map_sum_eq_toFinset _ (hnodup.filter _) pd.h, hflt_eq, Finset.sum_singleton]
    rw [hsum_full] at hgram
    unfold edgeInner
    change pd.h full = pd.h 0 - ip X (edgeVert1 e_max) (edgeVert2 e_max)
    linarith
  · intro e he
    by_contra hgt
    push Not at hgt
    have hq_lt := (hreal e_max he_max e he).mp hgt
    exact absurd hq_lt (not_lt.mpr (hall_le e he))

theorem prefix_two_h0_sub_sum_nonneg {g : ℝ → ℝ} {X : Config} {q : RankOrder}
    (hX : Valid X) (pd : PrefixData g X q) (hv : validRank q = true)
    {ms : Array Mask} (hms : sortedMasks ms = true)
    (hchain_sub : (chain q).all ms.contains = true) :
    0 ≤ 2 * pd.h 0 - (((ms.filter (· != 0)).toList).map pd.h).sum := by
  obtain ⟨e_min, he_min, _, h_edge_min⟩ := validRank_exists_min_edge hv
  obtain ⟨_, _, hsm_c⟩ := validRank_parts hv
  have hgram := pd.gram (edgeVert1 e_min) (edgeVert2 e_min)
  have hne : edgeVert1 e_min ≠ edgeVert2 e_min := (edgeVert_lt e_min he_min).ne
  rw [ite_eq_right hne, edge_of_lt_verts e_min he_min] at hgram
  have hsum_eq : (((ms.filter (· != 0)).toList).map pd.h).sum =
      (((chain q).toList.filter fun c => hasEdge c e_min).map pd.h).sum := by
    rw [Array.toList_filter]
    have h1 := nodup_filter_sum_eq_of_support (sortedMasks_nodup hms) (sortedMasks_nodup hsm_c)
      pd.h (· != 0)
      (fun c _ hwh => by
        have hpos : 0 < pd.h c := lt_of_le_of_ne (pd.distanceSupport c).1 (Ne.symm hwh)
        exact Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp ((pd.distanceSupport c).2.mp hpos)))
      (fun c hc _ => by
        have hlen_c : (chain q).toList.length = (chain q).size := Array.length_toList
        rw [List.mem_iff_getElem] at hc
        obtain ⟨idx, hidx_l, rfl⟩ := hc
        have hidx : idx < (chain q).size := by rw [← hlen_c]; exact hidx_l
        exact Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp
          (Array.all_eq_true.mp hchain_sub idx hidx)))
    rw [h1]
    have hflt : (chain q).toList.filter (· != 0) = (chain q).toList.filter (fun c => hasEdge c e_min) := by
      refine List.filter_congr fun c hc => ?_
      rw [h_edge_min c hc]
      cases c == 0 <;> rfl
    rw [hflt]
  rw [hsum_eq]
  have hip_ge : -1 ≤ ip X (edgeVert1 e_min) (edgeVert2 e_min) :=
    (Solutions.Foundation.f1.bounds X hX (edgeVert1 e_min) (edgeVert2 e_min) hne).1
  linarith [pd.distanceEmpty, hgram, hip_ge]

theorem prefix_h0_sub_hfull_nonneg {f : ℝ → ℝ} {X : Config} {q : RankOrder}
    (d : StressData f X) (pd : PrefixData (deriv f) X q)
    (hreal : Realizes X q) (hv : validRank q = true) :
    0 ≤ pd.h 0 - pd.h full := by
  obtain ⟨e_max, _, hfull_eq, hall_le⟩ := prefix_h_full_eq pd hreal hv
  obtain ⟨e₀, he₀, hnonneg⟩ := max_edgeInner_nonneg d
  have hle := hall_le e₀ he₀
  linarith

theorem prefix_contact_five_pos {g : ℝ → ℝ} {X : Config} {q : RankOrder}
    (pd : PrefixData g X q) (hreal : Realizes X q) (hv : validRank q = true)
    (hc5 : ContactBound X (1 / 5)) :
    0 < 5 * pd.h full - 4 * pd.h 0 := by
  obtain ⟨e_max, he_max, hfull_eq, _⟩ := prefix_h_full_eq pd hreal hv
  have hne : edgeVert1 e_max ≠ edgeVert2 e_max := (edgeVert_lt e_max he_max).ne
  have hlt : edgeInner X e_max < 1 / 5 := hc5 (edgeVert1 e_max) (edgeVert2 e_max) hne
  linarith [pd.distanceEmpty]

theorem prefix_contact_ten_pos {g : ℝ → ℝ} {X : Config} {q : RankOrder}
    (pd : PrefixData g X q) (hreal : Realizes X q) (hv : validRank q = true)
    (hc10 : ContactBound X (3 / 10)) :
    0 < 10 * pd.h full - 7 * pd.h 0 := by
  obtain ⟨e_max, he_max, hfull_eq, _⟩ := prefix_h_full_eq pd hreal hv
  have hne : edgeVert1 e_max ≠ edgeVert2 e_max := (edgeVert_lt e_max he_max).ne
  have hlt : edgeInner X e_max < 3 / 10 := hc10 (edgeVert1 e_max) (edgeVert2 e_max) hne
  linarith [pd.distanceEmpty]

/-! ### Part 4: Affine and plane Plücker rows + complete `distanceRows` positivity -/

private lemma vertices_eq : vertices = [0, 1, 2, 3, 4] := rfl

lemma affine_plucker_row_pos {f : ℝ → ℝ} {X : Config} (gd : OrderedGaleData f X)
    {i : ℕ} (hi : i < 4) :
    let a := (vertices.filter (· != i)).toArray.map fun j => (0, edge i j, sign i j)
    let b := (vertices.filter (· != i + 1)).toArray.map fun j => (0, edge (i + 1) j, -sign (i + 1) j)
    0 < (((a ++ b).toList).map fun (_, e, k) => (k : ℝ) * edgePlucker gd.data e).sum := by
  intro a b
  let i' : Vertex := ⟨i, by omega⟩
  let ip1 : Vertex := ⟨i + 1, by omega⟩
  have hsum_v : ∀ (u : Vertex),
      (((vertices.filter (· != u.val)).map fun j =>
        ((sign u.val j : ℤ) : ℝ) * edgePlucker gd.data (edge u.val j)).sum) = -gd.data.ξ u := by
    intro u
    rw [← gd.xiFromP u]
    have hdiag : ∀ v : Vertex, plucker gd.data v v = 0 := fun v => by unfold plucker; ring
    have hv0 : (0 : Vertex).val = 0 := by decide
    have hv1 : (1 : Vertex).val = 1 := by decide
    have hv2 : (2 : Vertex).val = 2 := by decide
    have hv3 : (3 : Vertex).val = 3 := by decide
    have hv4 : (4 : Vertex).val = 4 := by decide
    have hf0 : ([0, 1, 2, 3, 4] : List ℕ).filter (· != 0) = [1, 2, 3, 4] := by decide
    have hf1 : ([0, 1, 2, 3, 4] : List ℕ).filter (· != 1) = [0, 2, 3, 4] := by decide
    have hf2 : ([0, 1, 2, 3, 4] : List ℕ).filter (· != 2) = [0, 1, 3, 4] := by decide
    have hf3 : ([0, 1, 2, 3, 4] : List ℕ).filter (· != 3) = [0, 1, 2, 4] := by decide
    have hf4 : ([0, 1, 2, 3, 4] : List ℕ).filter (· != 4) = [0, 1, 2, 3] := by decide
    have hu_cases : ∀ v : Vertex, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by decide
    rcases hu_cases u with rfl | rfl | rfl | rfl | rfl
    · rw [Fin.sum_univ_five, hdiag 0, vertices_eq, hv0, hf0]
      have h1 := sign_mul_edgePlucker gd.data (by decide : (0 : Vertex) ≠ 1)
      have h2 := sign_mul_edgePlucker gd.data (by decide : (0 : Vertex) ≠ 2)
      have h3 := sign_mul_edgePlucker gd.data (by decide : (0 : Vertex) ≠ 3)
      have h4 := sign_mul_edgePlucker gd.data (by decide : (0 : Vertex) ≠ 4)
      rw [hv0, hv1] at h1; rw [hv0, hv2] at h2; rw [hv0, hv3] at h3; rw [hv0, hv4] at h4
      simp only [List.map, List.sum_cons, List.sum_nil]
      linarith
    · rw [Fin.sum_univ_five, hdiag 1, vertices_eq, hv1, hf1]
      have h0 := sign_mul_edgePlucker gd.data (by decide : (1 : Vertex) ≠ 0)
      have h2 := sign_mul_edgePlucker gd.data (by decide : (1 : Vertex) ≠ 2)
      have h3 := sign_mul_edgePlucker gd.data (by decide : (1 : Vertex) ≠ 3)
      have h4 := sign_mul_edgePlucker gd.data (by decide : (1 : Vertex) ≠ 4)
      rw [hv1, hv0] at h0; rw [hv1, hv2] at h2; rw [hv1, hv3] at h3; rw [hv1, hv4] at h4
      simp only [List.map, List.sum_cons, List.sum_nil]
      linarith
    · rw [Fin.sum_univ_five, hdiag 2, vertices_eq, hv2, hf2]
      have h0 := sign_mul_edgePlucker gd.data (by decide : (2 : Vertex) ≠ 0)
      have h1 := sign_mul_edgePlucker gd.data (by decide : (2 : Vertex) ≠ 1)
      have h3 := sign_mul_edgePlucker gd.data (by decide : (2 : Vertex) ≠ 3)
      have h4 := sign_mul_edgePlucker gd.data (by decide : (2 : Vertex) ≠ 4)
      rw [hv2, hv0] at h0; rw [hv2, hv1] at h1; rw [hv2, hv3] at h3; rw [hv2, hv4] at h4
      simp only [List.map, List.sum_cons, List.sum_nil]
      linarith
    · rw [Fin.sum_univ_five, hdiag 3, vertices_eq, hv3, hf3]
      have h0 := sign_mul_edgePlucker gd.data (by decide : (3 : Vertex) ≠ 0)
      have h1 := sign_mul_edgePlucker gd.data (by decide : (3 : Vertex) ≠ 1)
      have h2 := sign_mul_edgePlucker gd.data (by decide : (3 : Vertex) ≠ 2)
      have h4 := sign_mul_edgePlucker gd.data (by decide : (3 : Vertex) ≠ 4)
      rw [hv3, hv0] at h0; rw [hv3, hv1] at h1; rw [hv3, hv2] at h2; rw [hv3, hv4] at h4
      simp only [List.map, List.sum_cons, List.sum_nil]
      linarith
    · rw [Fin.sum_univ_five, hdiag 4, vertices_eq, hv4, hf4]
      have h0 := sign_mul_edgePlucker gd.data (by decide : (4 : Vertex) ≠ 0)
      have h1 := sign_mul_edgePlucker gd.data (by decide : (4 : Vertex) ≠ 1)
      have h2 := sign_mul_edgePlucker gd.data (by decide : (4 : Vertex) ≠ 2)
      have h3 := sign_mul_edgePlucker gd.data (by decide : (4 : Vertex) ≠ 3)
      rw [hv4, hv0] at h0; rw [hv4, hv1] at h1; rw [hv4, hv2] at h2; rw [hv4, hv3] at h3
      simp only [List.map, List.sum_cons, List.sum_nil]
      linarith
  have ha_eq : ((a.toList).map fun (_, e, k) => (k : ℝ) * edgePlucker gd.data e).sum =
      -gd.data.ξ i' := by
    dsimp only [a]
    rw [Array.toList_map, List.toList_toArray, List.map_map]
    exact hsum_v i'
  have hb_eq : ((b.toList).map fun (_, e, k) => (k : ℝ) * edgePlucker gd.data e).sum =
      gd.data.ξ ip1 := by
    dsimp only [b]
    rw [Array.toList_map, List.toList_toArray, List.map_map]
    have hmap : List.map ((fun p : ℕ × Edge × ℤ => (p.2.2 : ℝ) * edgePlucker gd.data p.2.1) ∘
          fun j => (0, edge (i + 1) j, -sign (i + 1) j)) (vertices.filter (· != i + 1)) =
        List.map (fun j => (-1 : ℝ) * (((sign (i + 1) j : ℤ) : ℝ) * edgePlucker gd.data (edge (i + 1) j)))
          (vertices.filter (· != i + 1)) := by
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, Int.cast_neg]
      ring
    rw [hmap, List.sum_map_mul_left, hsum_v ip1]
    ring
  rw [Array.toList_append, List.map_append, List.sum_append, ha_eq, hb_eq]
  have hlt : gd.data.ξ i' < gd.data.ξ ip1 := gd.orderedXi (show i' < ip1 by change i < i + 1; omega)
  linarith

private lemma parity_cast (n : ℕ) : ((parity n : ℤ) : ℝ) = (-1 : ℝ) ^ n := by
  unfold parity
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hmod : (2 * k) % 2 = 0 := by omega
    simp [hmod, pow_mul]
  · have hmod : (2 * k + 1) % 2 = 1 := by omega
    simp [hmod, pow_add, pow_mul]

private lemma plane_term_eq_signedComplement {f : ℝ → ℝ} {X : Config} (d : StressData f X)
    (a b c : Vertex) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let outside := exteriors a.val b.val c.val
    let inversions := (if a.val > b.val then 1 else 0) + (if a.val > c.val then 1 else 0) +
      (if b.val > c.val then 1 else 0)
    ((parity (a.val + b.val + c.val + inversions) : ℤ) : ℝ) *
      edgePlucker d (edge outside[0]! outside[1]!) =
      signedComplement d a b c := by
  intro outside inversions
  have hout_spec : ∀ a b c : Vertex, a ≠ b → a ≠ c → b ≠ c →
      let out := exteriors a.val b.val c.val
      (remaining a b c).getD 0 0 < (remaining a b c).getD 1 0 ∧
        edge out[0]! out[1]! = edge ((remaining a b c).getD 0 0).val ((remaining a b c).getD 1 0).val := by
    decide
  obtain ⟨hrem_lt, hedge_eq⟩ := hout_spec a b c hab hac hbc
  rw [parity_cast, pow_add, hedge_eq, edgePlucker_lt d hrem_lt]
  unfold signedComplement permutationSign
  have hinv : inversions = (if a > b then 1 else 0) + (if a > c then 1 else 0) + (if b > c then 1 else 0) := rfl
  rw [hinv]
  ring

private def stepPlane (i j k : ℕ) (row : DistanceRow) (s : ℕ) : DistanceRow :=
  [(j, k, s, (1 : ℤ)), (i, k, s, (-1 : ℤ)), (i, j, s, (1 : ℤ))].foldl
    (fun r (a, b, c0, coeff) =>
      let outside := exteriors a b c0
      let inversions := (if a > b then 1 else 0) + (if a > c0 then 1 else 0) + (if b > c0 then 1 else 0)
      let t := parity (a + b + c0 + inversions) * (-parity (i + j + k)) * coeff
      r.push (0, edge outside[0]! outside[1]!, t))
    row

private def buildPlaneRow (i j k : ℕ) : DistanceRow :=
  (exteriors i j k).foldl (stepPlane i j k) #[]

private lemma buildPlaneRow_entries {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk5 : k < 5) :
    ∀ entry ∈ (buildPlaneRow i j k).toList, entry.1 = 0 ∧ entry.2.1 < 10 := by
  have hout_edge_lt : ∀ a b c0 : Vertex, a ≠ b → a ≠ c0 → b ≠ c0 →
      edge (exteriors a.val b.val c0.val)[0]! (exteriors a.val b.val c0.val)[1]! < 10 := by
    decide
  have hext_mem : ∀ u v w : Vertex, ∀ s ∈ exteriors u.val v.val w.val,
      s < 5 ∧ s ≠ u.val ∧ s ≠ v.val ∧ s ≠ w.val := by
    decide
  let i' : Vertex := ⟨i, by omega⟩
  let j' : Vertex := ⟨j, by omega⟩
  let k' : Vertex := ⟨k, hk5⟩
  have hij' : i' ≠ j' := fun h => hij.ne (congrArg Fin.val h)
  have hjk' : j' ≠ k' := fun h => hjk.ne (congrArg Fin.val h)
  have hik' : i' ≠ k' := fun h => (lt_trans hij hjk).ne (congrArg Fin.val h)
  unfold buildPlaneRow
  refine foldl_preserve_forall (exteriors i j k) #[] (stepPlane i j k)
    (fun _ h => absurd h List.not_mem_nil) ?_
  intro acc s hs hacc
  obtain ⟨hs5, hsi, hsj, hsk⟩ := hext_mem i' j' k' s hs
  let s' : Vertex := ⟨s, hs5⟩
  have hs'i : j' ≠ s' ∧ k' ≠ s' ∧ i' ≠ s' :=
    ⟨fun h => hsj (congrArg Fin.val h).symm,
     fun h => hsk (congrArg Fin.val h).symm,
     fun h => hsi (congrArg Fin.val h).symm⟩
  unfold stepPlane
  refine foldl_preserve_forall [(j, k, s, (1 : ℤ)), (i, k, s, (-1 : ℤ)), (i, j, s, (1 : ℤ))] acc _ hacc ?_
  intro acc2 quad hq hacc2 entry hent
  rcases quad with ⟨a, b, c0, coeff⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hent
  rcases hent with hprev | rfl
  · exact hacc2 entry hprev
  · refine ⟨rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h1 | h2 | h3
    · have heq : a = j ∧ b = k ∧ c0 = s := ⟨by simpa using congrArg Prod.fst h1,
        by simpa using congrArg (Prod.fst ∘ Prod.snd) h1,
        by simpa using congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h1⟩
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact hout_edge_lt j' k' s' hjk' hs'i.1 hs'i.2.1
    · have heq : a = i ∧ b = k ∧ c0 = s := ⟨by simpa using congrArg Prod.fst h2,
        by simpa using congrArg (Prod.fst ∘ Prod.snd) h2,
        by simpa using congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h2⟩
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact hout_edge_lt i' k' s' hik' hs'i.2.2 hs'i.2.1
    · have heq : a = i ∧ b = j ∧ c0 = s := ⟨by simpa using congrArg Prod.fst h3,
        by simpa using congrArg (Prod.fst ∘ Prod.snd) h3,
        by simpa using congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h3⟩
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact hout_edge_lt i' j' s' hij' hs'i.2.2 hs'i.1

lemma plane_plucker_row_pos {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config}
    (hf : SeriesData f c) (hc7 : PositiveAtLeast 7 c) (hout : OutsideMinimum f X)
    (gd : OrderedGaleData f X) {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hk5 : k < 5) :
    0 < (((buildPlaneRow i j k).toList).map fun (_, e, w) => (w : ℝ) * edgePlucker gd.data e).sum := by
  let i' : Vertex := ⟨i, by omega⟩
  let j' : Vertex := ⟨j, by omega⟩
  let k' : Vertex := ⟨k, by omega⟩
  have hij' : i' < j' := hij
  have hjk' : j' < k' := hjk
  have hik' : i' < k' := lt_trans hij' hjk'
  have hplane := Solutions.Geometry.g11.plane f c X gd hf hc7 hout i' j' k' hij' hjk'
  have hext_eq : ∀ u v w : Vertex, u < v → v < w →
      exteriors u.val v.val w.val = (remaining u v w).map Fin.val := by
    decide
  have hrem_spec : ∀ u v w : Vertex, u < v → v < w →
      ∀ s ∈ remaining u v w, s ≠ u ∧ s ≠ v ∧ s ≠ w := by
    decide
  unfold buildPlaneRow
  rw [hext_eq i' j' k' hij' hjk']
  have hpush3 : ∀ (acc : DistanceRow) (s : Vertex), s ∈ remaining i' j' k' →
      (((stepPlane i j k acc s.val).toList).map fun (_, e, w) => (w : ℝ) * edgePlucker gd.data e).sum =
      ((acc.toList).map fun (_, e, w) => (w : ℝ) * edgePlucker gd.data e).sum +
        (-(-1 : ℝ) ^ (i + j + k)) *
          (signedComplement gd.data j' k' s - signedComplement gd.data i' k' s +
            signedComplement gd.data i' j' s) := by
    intro acc s hs
    obtain ⟨hsi, hsj, hsk⟩ := hrem_spec i' j' k' hij' hjk' s hs
    unfold stepPlane
    dsimp only [List.foldl_cons, List.foldl_nil]
    simp only [Array.toList_push, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have t1 := plane_term_eq_signedComplement gd.data j' k' s hjk'.ne hsj.symm hsk.symm
    have t2 := plane_term_eq_signedComplement gd.data i' k' s hik'.ne hsi.symm hsk.symm
    have t3 := plane_term_eq_signedComplement gd.data i' j' s hij'.ne hsi.symm hsj.symm
    push_cast
    rw [parity_cast (i + j + k)]
    dsimp only at t1 t2 t3
    linear_combination (-(-1 : ℝ) ^ (i + j + k)) * t1 - (-(-1 : ℝ) ^ (i + j + k)) * t2 +
      (-(-1 : ℝ) ^ (i + j + k)) * t3
  have hfold_rem : ∀ (l : List Vertex) (acc : DistanceRow),
      (∀ s ∈ l, s ∈ remaining i' j' k') →
      (((l.map Fin.val).foldl (stepPlane i j k) acc).toList.map
        fun (_, e, w) => (w : ℝ) * edgePlucker gd.data e).sum =
      ((acc.toList).map fun (_, e, w) => (w : ℝ) * edgePlucker gd.data e).sum +
        (-(-1 : ℝ) ^ (i + j + k)) *
          ((l.map fun s => signedComplement gd.data j' k' s - signedComplement gd.data i' k' s +
            signedComplement gd.data i' j' s).sum) := by
    intro l acc hl
    induction l generalizing acc with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.map_cons, List.foldl_cons, List.sum_cons]
        rw [ih (stepPlane i j k acc hd.val) (fun s hs => hl s (.tail _ hs)),
            hpush3 acc hd (hl hd (.head _))]
        ring
  rw [hfold_rem (remaining i' j' k') #[] (fun s hs => hs)]
  simpa using hplane

/-- Complete structural and positivity theorem for `distanceRows ms num den`.
Directly proves both `(c, e, w) ∈ dr` validity AND both pure-Plücker (`c = 0`) and `h`-weighted
positivity so `B08` can reuse it verbatim! -/
theorem distanceRows_spec {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config} {q : RankOrder}
    (hf : SeriesData f c) (hc7 : PositiveAtLeast 7 c) (hout : OutsideMinimum f X)
    (gd : OrderedGaleData f X) (hreal : Realizes X q) (hv : validRank q = true)
    (pd : PrefixData (deriv f) X q)
    {ms : Array Mask} (hms : sortedMasks ms = true)
    (hchain_sub : (chain q).all ms.contains = true)
    {num den : ℕ}
    (hcontact_row : 0 ≤ (den : ℝ) * pd.h full - ((den - num : ℕ) : ℝ) * pd.h 0) :
    ∀ dr ∈ (distanceRows ms num den).toList,
      (∀ t ∈ dr.toList, t.1 ∈ ms.toList ∧ t.2.1 < 10) ∧
        ((∀ t ∈ dr.toList, t.1 = 0) ∧
          0 ≤ (dr.toList.map fun (_, e, w) => (w : ℝ) * edgePlucker gd.data e).sum ∨
          0 ≤ (dr.toList.map fun (cm, e, w) => (w : ℝ) * (pd.h cm * edgePlucker gd.data e)).sum) := by
  obtain ⟨_, _, h0_mem⟩ := sortedMasks_zero_mem hms
  obtain ⟨_, hfull_mem⟩ := sortedMasks_full_last hms
  let f1_step := fun (rows : Array DistanceRow) (e : ℕ) =>
    let rows := rows.push (#[(0, e, 2)] ++ (ms.filter (· != 0)).map (fun cm => (cm, e, -1)))
    let rows := rows.push #[(full, e, Int.ofNat den), (0, e, -Int.ofNat (den - num))]
    rows.push #[(0, e, 1), (full, e, -1)]
  let f2_step := fun (rows : Array DistanceRow) (i : ℕ) =>
    let a := (vertices.filter (· != i)).toArray.map fun j => (0, edge i j, sign i j)
    let b := (vertices.filter (· != i + 1)).toArray.map fun j => (0, edge (i + 1) j, -sign (i + 1) j)
    rows.push (a ++ b)
  let r1 := (List.range 10).foldl f1_step #[]
  let r2 := (List.range 4).foldl f2_step r1
  have hplane_for : ∀ i j k,
      Id.run (forIn (exteriors i j k) #[] fun s row => do
        let row2 ← forIn [(j, k, s, (1 : ℤ)), (i, k, s, (-1 : ℤ)), (i, j, s, (1 : ℤ))] row
          fun (a, b, c0, coeff) (r : DistanceRow) =>
            let outside := exteriors a b c0
            let inversions := (if a > b then 1 else 0) + (if a > c0 then 1 else 0) + (if b > c0 then 1 else 0)
            let t := parity (a + b + c0 + inversions) * (-parity (i + j + k)) * coeff
            pure (ForInStep.yield (r.push (0, edge outside[0]! outside[1]!, t)))
        pure (ForInStep.yield row2)) = buildPlaneRow i j k := by
    intro i j k
    have hin : ∀ s (row : DistanceRow),
        Id.run (forIn [(j, k, s, (1 : ℤ)), (i, k, s, (-1 : ℤ)), (i, j, s, (1 : ℤ))] row
          fun (a, b, c0, coeff) (r : DistanceRow) =>
            let outside := exteriors a b c0
            let inversions := (if a > b then 1 else 0) + (if a > c0 then 1 else 0) + (if b > c0 then 1 else 0)
            let t := parity (a + b + c0 + inversions) * (-parity (i + j + k)) * coeff
            pure (ForInStep.yield (r.push (0, edge outside[0]! outside[1]!, t)))) =
        stepPlane i j k row s := by
      intro s row
      exact forIn_list_yield _ _ _
    change Id.run (forIn (exteriors i j k) #[] fun s row =>
      pure (ForInStep.yield (Id.run (forIn [(j, k, s, (1 : ℤ)), (i, k, s, (-1 : ℤ)), (i, j, s, (1 : ℤ))] row
        fun (a, b, c0, coeff) (r : DistanceRow) =>
          let outside := exteriors a b c0
          let inversions := (if a > b then 1 else 0) + (if a > c0 then 1 else 0) + (if b > c0 then 1 else 0)
          let t := parity (a + b + c0 + inversions) * (-parity (i + j + k)) * coeff
          pure (ForInStep.yield (r.push (0, edge outside[0]! outside[1]!, t))))))) = buildPlaneRow i j k
    simp_rw [hin]
    exact forIn_list_yield _ _ _
  have hdr_eq : distanceRows ms num den =
      triples.foldl (fun rows (i, j, k) => rows.push (buildPlaneRow i j k)) r2 := by
    unfold distanceRows
    have hs1 : Id.run (forIn [:10] #[] fun e rows => pure (ForInStep.yield (f1_step rows e))) = r1 :=
      forIn_range_yield 10 #[] f1_step
    have hs2 : Id.run (forIn [:4] r1 fun i rows => pure (ForInStep.yield (f2_step rows i))) = r2 :=
      forIn_range_yield 4 r1 f2_step
    change Id.run (forIn triples
      (Id.run (forIn [:4]
        (Id.run (forIn [:10] #[] fun e rows => pure (ForInStep.yield (f1_step rows e))))
        fun i rows => pure (ForInStep.yield (f2_step rows i))))
      fun (i, j, k) (rows : Array DistanceRow) =>
        pure (ForInStep.yield (rows.push (Id.run (forIn (exteriors i j k) #[] fun s row => do
          let row2 ← forIn [(j, k, s, (1 : ℤ)), (i, k, s, (-1 : ℤ)), (i, j, s, (1 : ℤ))] row
            fun (a, b, c0, coeff) (r : DistanceRow) =>
              let outside := exteriors a b c0
              let inversions := (if a > b then 1 else 0) + (if a > c0 then 1 else 0) + (if b > c0 then 1 else 0)
              let t := parity (a + b + c0 + inversions) * (-parity (i + j + k)) * coeff
              pure (ForInStep.yield (r.push (0, edge outside[0]! outside[1]!, t)))
          pure (ForInStep.yield row2)))))) = _
    rw [hs1, hs2]
    simp_rw [hplane_for]
    exact forIn_list_yield _ _ _
  rw [hdr_eq]
  refine foldl_preserve_forall triples r2 _ ?_ ?_
  · refine foldl_preserve_forall (List.range 4) r1 _ ?_ ?_
    · refine foldl_preserve_forall (List.range 10) #[] _ (fun _ h => absurd h List.not_mem_nil) ?_
      intro acc e he hacc dr hdr
      have he10 : e < 10 := List.mem_range.mp he
      have hPe : 0 < edgePlucker gd.data e := edgePlucker_pos gd he10
      dsimp only [f1_step] at hdr
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hdr
      rcases hdr with ((hdr_acc | rfl) | rfl) | rfl
      · exact hacc dr hdr_acc
      · refine ⟨?_, Or.inr ?_⟩
        · intro t ht
          simp only [Array.toList_append, Array.toList_map, Array.toList_filter,
            List.mem_append, List.mem_singleton, List.mem_map, List.mem_filter] at ht
          rcases ht with rfl | ⟨cm, ⟨hcm, _⟩, rfl⟩
          · exact ⟨h0_mem, he10⟩
          · exact ⟨hcm, he10⟩
        · simp only [Array.toList_append, Array.toList_map, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton, List.map_map]
          have hfactor : (((ms.filter (· != 0)).toList.map
              ((fun p : Mask × Edge × ℤ => (p.2.2 : ℝ) * (pd.h p.1 * edgePlucker gd.data p.2.1)) ∘
                fun cm => (cm, e, (-1 : ℤ))))).sum =
            -(edgePlucker gd.data e * (((ms.filter (· != 0)).toList.map pd.h).sum)) := by
            have hmap : List.map
                ((fun p : Mask × Edge × ℤ => (p.2.2 : ℝ) * (pd.h p.1 * edgePlucker gd.data p.2.1)) ∘
                  fun cm => (cm, e, (-1 : ℤ))) (ms.filter (· != 0)).toList =
              List.map (fun cm => (-edgePlucker gd.data e) * pd.h cm) (ms.filter (· != 0)).toList := by
              refine List.map_congr_left fun cm _ => ?_
              simp only [Function.comp_apply]
              push_cast
              ring
            rw [hmap, List.sum_map_mul_left]
            ring
          rw [hfactor]
          have hdiff := prefix_two_h0_sub_sum_nonneg hout.1.1 pd hv hms hchain_sub
          have hprod := mul_nonneg hdiff hPe.le
          push_cast
          linarith
      · refine ⟨?_, Or.inr ?_⟩
        · intro t ht
          change t ∈ [(full, e, Int.ofNat den), (0, e, -Int.ofNat (den - num))] at ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact ⟨hfull_mem, he10⟩
          · exact ⟨h0_mem, he10⟩
        · change 0 ≤ ([ (full, e, Int.ofNat den), (0, e, -Int.ofNat (den - num)) ].map
              fun (cm, e0, w) => (w : ℝ) * (pd.h cm * edgePlucker gd.data e0)).sum
          simp only [List.map, List.sum_cons, List.sum_nil, add_zero,
            Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_neg]
          have hprod := mul_nonneg hcontact_row hPe.le
          linarith
      · refine ⟨?_, Or.inr ?_⟩
        · intro t ht
          change t ∈ [(0, e, (1 : ℤ)), (full, e, (-1 : ℤ))] at ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact ⟨h0_mem, he10⟩
          · exact ⟨hfull_mem, he10⟩
        · change 0 ≤ ([ (0, e, (1 : ℤ)), (full, e, (-1 : ℤ)) ].map
              fun (cm, e0, w) => (w : ℝ) * (pd.h cm * edgePlucker gd.data e0)).sum
          simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
          have hdiff := prefix_h0_sub_hfull_nonneg gd.data pd hreal hv
          have hprod := mul_nonneg hdiff hPe.le
          push_cast
          linarith
    · intro acc i hi hacc dr hdr
      have hi4 : i < 4 := List.mem_range.mp hi
      dsimp only [f2_step] at hdr
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hdr
      rcases hdr with hdr_acc | rfl
      · exact hacc dr hdr_acc
      · refine ⟨?_, Or.inl ⟨?_, (affine_plucker_row_pos gd hi4).le⟩⟩
        · intro t ht
          simp only [Array.toList_append, Array.toList_map,
            List.mem_append, List.mem_map, List.mem_filter, vertices, List.mem_range] at ht
          rcases ht with ⟨j, ⟨hj5, hji⟩, rfl⟩ | ⟨j, ⟨hj5, hjip1⟩, rfl⟩
          · exact ⟨h0_mem, edge_lt_ten i (by omega) j hj5 (bne_iff_ne.mp hji).symm⟩
          · exact ⟨h0_mem, edge_lt_ten (i + 1) (by omega) j hj5 (bne_iff_ne.mp hjip1).symm⟩
        · intro t ht
          simp only [Array.toList_append, Array.toList_map,
            List.mem_append, List.mem_map] at ht
          rcases ht with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> rfl
  · intro acc t ht hacc dr hdr
    rcases t with ⟨i, j, k⟩
    have htri : ∀ x ∈ triples, x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 < 5 := by decide
    obtain ⟨hij, hjk, hk5⟩ := htri (i, j, k) ht
    dsimp only at hij hjk hk5
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hdr
    rcases hdr with hdr_acc | rfl
    · exact hacc dr hdr_acc
    · have hent := buildPlaneRow_entries hij hjk hk5
      refine ⟨fun e0 he0 => ⟨(hent e0 he0).1 ▸ h0_mem, (hent e0 he0).2⟩,
        Or.inl ⟨fun e0 he0 => (hent e0 he0).1, (plane_plucker_row_pos hf hc7 hout gd hij hjk hk5).le⟩⟩

/-! ### Part 5: `twoSystem` coordinate vector, feasibility, and `B04` theorem -/

def twoCoord (ms : Array Mask) (h v : Mask → ℝ) (P : Edge → ℝ) (k : ℕ) : ℝ :=
  let idx := k / 10
  let e := k % 10
  if hlt : idx < ms.size then
    h ms[idx] * P e
  else if hlt2 : idx - ms.size < (ms.filter (· != full)).size then
    v (ms.filter (· != full))[idx - ms.size] * P e
  else
    0

lemma twoCoord_x {ms : Array Mask} (hms : sortedMasks ms = true)
    (h v : Mask → ℝ) (P : Edge → ℝ) {cm : Mask} (hcm : cm ∈ ms.toList) {e : Edge} (he : e < 10) :
    twoCoord ms h v P ((maskIndex ms).getD cm 0 * 10 + e) = h cm * P e := by
  have hlen : ms.toList.length = ms.size := Array.length_toList
  rw [List.mem_iff_getElem] at hcm
  obtain ⟨idx, hidx_l, rfl⟩ := hcm
  have hidx : idx < ms.size := by rw [← hlen]; exact hidx_l
  have hget_eq : ms.toList[idx]'hidx_l = ms[idx]'hidx := rfl
  rw [hget_eq, maskIndex_getD (sortedMasks_nodup hms) hidx]
  unfold twoCoord
  have hdiv : (idx * 10 + e) / 10 = idx := by
    rw [Nat.mul_comm idx 10, Nat.mul_add_div (by decide : 0 < 10), Nat.div_eq_of_lt he, add_zero]
  have hmod : (idx * 10 + e) % 10 = e := by
    rw [Nat.mul_comm idx 10, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
  simp [hdiv, hmod, hidx]

lemma twoCoord_z {ms : Array Mask} (hms : sortedMasks ms = true)
    (h v : Mask → ℝ) (P : Edge → ℝ) {dm : Mask}
    (hdm : dm ∈ (ms.filter (· != full)).toList) {e : Edge} (he : e < 10) :
    twoCoord ms h v P (ms.size * 10 + ((maskIndex ms).getD dm 0 * 10 + e)) = v dm * P e := by
  obtain ⟨hds_sz, _, hds_eq, _⟩ := sortedMasks_ds_props hms
  have hlen_ds : (ms.filter (· != full)).toList.length = (ms.filter (· != full)).size :=
    Array.length_toList
  rw [List.mem_iff_getElem] at hdm
  obtain ⟨idx, hidx_l, rfl⟩ := hdm
  have hidx_ds : idx < (ms.filter (· != full)).size := by rw [← hlen_ds]; exact hidx_l
  have hget_eq : (ms.filter (· != full)).toList[idx]'hidx_l = (ms.filter (· != full))[idx]'hidx_ds := rfl
  have hidx_ms : idx < ms.size := by omega
  have hd_ms : (ms.filter (· != full))[idx]'hidx_ds = ms[idx]'hidx_ms := hds_eq idx hidx_ds
  have hmi : (maskIndex ms).getD ((ms.filter (· != full))[idx]'hidx_ds) 0 = idx := by
    rw [hd_ms]
    exact maskIndex_getD (sortedMasks_nodup hms) hidx_ms
  rw [hget_eq, hmi]
  unfold twoCoord
  have hrew : ms.size * 10 + (idx * 10 + e) = 10 * (ms.size + idx) + e := by ring
  have hdiv : (ms.size * 10 + (idx * 10 + e)) / 10 = ms.size + idx := by
    rw [hrew, Nat.mul_add_div (by decide : 0 < 10), Nat.div_eq_of_lt he, add_zero]
  have hmod : (ms.size * 10 + (idx * 10 + e)) % 10 = e := by
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
  have hnlt : ¬ ms.size + idx < ms.size := by omega
  have hsub : ms.size + idx - ms.size = idx := by omega
  simp [hdiv, hmod, hnlt, hsub, hidx_ds]

/-- Core `TwoFactorLift` theorem parameterized only by the `1/5` and `3/10` contact bounds. -/
theorem twoFactorLift_of_contact
    (hContact5 : ∀ f c X, SeriesData f c → PositiveAtLeast 7 c → Valid X →
      energy f X ≤ energy f tbp → ContactBound X (1 / 5))
    (hContact10 : ∀ f c X, SeriesData f c → PositiveAtLeast 7 c → Valid X →
      energy f X ≤ energy f tbp → ContactBound X (3 / 10)) :
    TwoFactorLift := by
  intro f X q c hf hc7 hout gd hreal pd m happ hsupp _hthree
  unfold approvedModel at happ
  rcases Bool.and_eq_true_iff.mp happ with ⟨hvalid_m, hcut⟩
  unfold validModel at hvalid_m
  rcases Bool.and_eq_true_iff.mp hvalid_m with ⟨h1234, _⟩
  rcases Bool.and_eq_true_iff.mp h1234 with ⟨h123, _⟩
  rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, _⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hms_sorted, _⟩
  unfold supportedClaim at hsupp
  rcases Bool.and_eq_true_iff.mp hsupp with ⟨hsupp12, _⟩
  rcases Bool.and_eq_true_iff.mp hsupp12 with ⟨hv_rank, hchain_sub⟩
  obtain ⟨_, _, hsm_chain⟩ := validRank_parts hv_rank
  let ms := m.allowed
  let ds := ms.filter (· != full)
  let P := edgePlucker gd.data
  let y := twoCoord ms pd.h pd.v P
  let x := fun cm e => (maskIndex ms).getD cm 0 * 10 + e
  let z := fun dm e => ms.size * 10 + x dm e
  have hy_x : ∀ {cm e}, cm ∈ ms.toList → e < 10 → y (x cm e) = pd.h cm * P e :=
    fun hcm he => twoCoord_x hms_sorted pd.h pd.v P hcm he
  have hy_z : ∀ {dm e}, dm ∈ ds.toList → e < 10 → y (z dm e) = pd.v dm * P e :=
    fun hdm he => twoCoord_z hms_sorted pd.h pd.v P hdm he
  refine ⟨y, ?_, ?_, ?_⟩
  · -- Part A: Axes nonnegativity and exact support
    have haxes_eq : (twoSystem m).axes = (ms ++ ds).flatMap (fun cm => Array.replicate 10 { c := cm, d := none }) := by
      unfold twoSystem
      cases (!m.gramOnly) <;> rfl
    rw [haxes_eq]
    obtain ⟨hax_sz, hax_get⟩ := flatMap_replicate_ten_axes (ms ++ ds) (fun cm => { c := cm, d := none })
    intro j hj
    rw [hax_get j hj]
    have hj_bound : j < (ms.size + ds.size) * 10 := by
      rw [hax_sz, Array.size_append] at hj
      exact hj
    let idx := j / 10
    let e := j % 10
    have he10 : e < 10 := Nat.mod_lt j (by decide)
    have hPe : 0 < P e := edgePlucker_pos gd he10
    have hidx_tot : idx < ms.size + ds.size := by omega
    by_cases hidx_ms : idx < ms.size
    · have happ_get : (ms ++ ds)[idx]'(by rw [Array.size_append]; exact hidx_tot) = ms[idx] :=
        Array.getElem_append_left hidx_ms
      rw [happ_get]
      have hy_j : y j = pd.h ms[idx] * P e := by
        dsimp [y, twoCoord]
        simp [show j / 10 = idx from rfl, show j % 10 = e from rfl, hidx_ms]
      rw [hy_j]
      have hact_eq : axisActive q { c := ms[idx], d := none } = (chain q).contains ms[idx] := by
        simp [axisActive]
      rw [hact_eq]
      obtain ⟨hh_nn, hh_pos⟩ := pd.distanceSupport ms[idx]
      refine ⟨mul_nonneg hh_nn hPe.le, fun ha => mul_pos (hh_pos.mpr ha) hPe, fun ha => ?_⟩
      have hh0 : pd.h ms[idx] = 0 := by
        rcases hh_nn.lt_or_eq with hlt | heq
        · have htr := hh_pos.mp hlt
          rw [ha] at htr
          cases htr
        · exact heq.symm
      simp [hh0]
    · have hidx_ds : idx - ms.size < ds.size := by omega
      have happ_get : (ms ++ ds)[idx]'(by rw [Array.size_append]; exact hidx_tot) = ds[idx - ms.size] :=
        Array.getElem_append_right (Nat.le_of_not_lt hidx_ms)
      rw [happ_get]
      have hy_j : y j = pd.v ds[idx - ms.size] * P e := by
        dsimp [y, twoCoord]
        simp [show j / 10 = idx from rfl, show j % 10 = e from rfl, hidx_ms, hidx_ds, ds]
      rw [hy_j]
      have hact_eq : axisActive q { c := ds[idx - ms.size], d := none } = (chain q).contains ds[idx - ms.size] := by
        simp [axisActive]
      rw [hact_eq]
      have hne_full : ds[idx - ms.size] ≠ full :=
        (sortedMasks_ds_props hms_sorted).2.2.2 _ (Array.getElem_mem_toList hidx_ds)
      obtain ⟨hv_nn, hv_pos⟩ := pd.forceSupport ds[idx - ms.size]
      refine ⟨mul_nonneg hv_nn hPe.le, fun ha => mul_pos (hv_pos.mpr ⟨ha, hne_full⟩) hPe, fun ha => ?_⟩
      have hv0 : pd.v ds[idx - ms.size] = 0 := by
        rcases hv_nn.lt_or_eq with hlt | heq
        · have htr := (hv_pos.mp hlt).1
          rw [ha] at htr
          cases htr
        · exact heq.symm
      simp [hv0]
  · -- Part B: Equality rows (`eqs`)
    obtain ⟨_, _, h0_mem⟩ := sortedMasks_zero_mem hms_sorted
    have hgram_row : ∀ i ∈ vertices, ∀ j ∈ vertices,
        let terms := vertices.foldl (fun acc k =>
          if k != j then
            let s := sign k j
            let e := edge k j
            let acc := acc.push (x 0 e, s)
            if i != k then
              ms.toList.foldl (fun acc2 cm =>
                if hasEdge cm (edge i k) then acc2.push (x cm e, -s) else acc2) acc
            else acc
          else acc) #[]
        rowValue (normalized terms) y = 0 := by
      intro i hi j hj terms
      have hi5 : i < 5 := List.mem_range.mp hi
      have hj5 : j < 5 := List.mem_range.mp hj
      let i' : Vertex := ⟨i, hi5⟩
      let j' : Vertex := ⟨j, hj5⟩
      rw [rowValue_normalized]
      let g_gram := fun (acc : Row) (k : ℕ) =>
        if k != j then
          let s := sign k j
          let e := edge k j
          let acc := acc.push (x 0 e, s)
          if i != k then
            ms.toList.foldl (fun acc2 cm =>
              if hasEdge cm (edge i k) then acc2.push (x cm e, -s) else acc2) acc
          else acc
        else acc
      have hstep_k : ∀ (r : Row) (k : ℕ) (hk : k ∈ vertices),
          rowValue (g_gram r k) y =
            rowValue r y + ip X i' ⟨k, List.mem_range.mp hk⟩ *
              plucker gd.data ⟨k, List.mem_range.mp hk⟩ j' := by
        intro r k hk
        have hk5 : k < 5 := List.mem_range.mp hk
        let k' : Vertex := ⟨k, hk5⟩
        change rowValue (g_gram r k) y = rowValue r y + ip X i' k' * plucker gd.data k' j'
        dsimp only [g_gram]
        by_cases hkj : k = j
        · have hkj_f : (k != j) = false := bne_eq_false_iff_eq.mpr hkj
          have hk'j' : k' = j' := Fin.ext hkj
          have hp0 : plucker gd.data k' j' = 0 := by rw [hk'j']; unfold plucker; ring
          simp only [hkj_f, Bool.false_eq_true, ↓reduceIte, hp0, mul_zero, add_zero]
        · have hkj_bne : (k != j) = true := bne_iff_ne.mpr hkj
          have hk'j' : k' ≠ j' := fun h => hkj (congrArg Fin.val h)
          have he_lt : edge k j < 10 := edge_lt_ten k hk5 j hj5 hkj
          have hy0 : y (x 0 (edge k j)) = pd.h 0 * P (edge k j) := hy_x h0_mem he_lt
          have hsP : ((sign k j : ℤ) : ℝ) * P (edge k j) = plucker gd.data k' j' :=
            sign_mul_edgePlucker gd.data hk'j'
          simp only [hkj_bne, ↓reduceIte]
          by_cases hik : i = k
          · have hik_f : (i != k) = false := bne_eq_false_iff_eq.mpr hik
            have hi'k' : i' = k' := Fin.ext hik
            have hgram_ii : ip X i' k' = pd.h 0 := by
              rw [hi'k', pd.gram k' k']
              simp
            simp only [hik_f, Bool.false_eq_true, ↓reduceIte, rowValue_push, hy0]
            rw [hgram_ii]
            linear_combination pd.h 0 * hsP
          · have hik_bne : (i != k) = true := bne_iff_ne.mpr hik
            have hi'k' : i' ≠ k' := fun h => hik (congrArg Fin.val h)
            simp only [hik_bne, ↓reduceIte]
            have hinner := foldl_rowValue_add ms.toList (r.push (x 0 (edge k j), sign k j))
              (fun acc2 cm => if hasEdge cm (edge i k) then acc2.push (x cm (edge k j), -sign k j) else acc2)
              (fun cm => if hasEdge cm (edge i k) then -((sign k j : ℤ) : ℝ) * (pd.h cm * P (edge k j)) else 0)
              y
              (fun acc2 cm hcm => by
                by_cases hh : hasEdge cm (edge i k) = true
                · simp only [hh, ↓reduceIte, rowValue_push, Int.cast_neg]
                  rw [hy_x hcm he_lt]
                · simp [hh])
            rw [hinner, rowValue_push, hy0]
            have hms_sum : (ms.toList.map (fun cm =>
                if hasEdge cm (edge i k) = true then -((sign k j : ℤ) : ℝ) * (pd.h cm * P (edge k j)) else 0)).sum =
              -(((ms.toList.filter fun cm => hasEdge cm (edge i k)).map pd.h).sum) *
                (((sign k j : ℤ) : ℝ) * P (edge k j)) := by
              have hflt_sum : ∀ (l : List Mask),
                  (l.map (fun cm => if hasEdge cm (edge i k) = true then
                    -((sign k j : ℤ) : ℝ) * (pd.h cm * P (edge k j)) else 0)).sum =
                  -(((l.filter fun cm => hasEdge cm (edge i k)).map pd.h).sum) *
                    (((sign k j : ℤ) : ℝ) * P (edge k j)) := by
                intro l
                induction l with
                | nil => simp
                | cons hd tl ih =>
                    by_cases hh : hasEdge hd (edge i k) = true
                    · simp only [List.map_cons, List.sum_cons, hh, ↓reduceIte, List.filter_cons_of_pos]
                      rw [ih]; ring
                    · have hhf : hasEdge hd (edge i k) = false := Bool.eq_false_iff.mpr hh
                      rw [List.filter_cons]
                      simp only [List.map_cons, List.sum_cons, hhf, Bool.false_eq_true, ↓reduceIte, zero_add]
                      exact ih
              exact hflt_sum ms.toList
            rw [hms_sum]
            have htr := nodup_filter_sum_eq_of_support (sortedMasks_nodup hms_sorted)
              (sortedMasks_nodup hsm_chain) pd.h (fun cm => hasEdge cm (edge i k))
              (fun cm _ hwh => by
                have hpos : 0 < pd.h cm := lt_of_le_of_ne (pd.distanceSupport cm).1 (Ne.symm hwh)
                exact Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp ((pd.distanceSupport cm).2.mp hpos)))
              (fun cm hcm _ => by
                have hlen_c : (chain q).toList.length = (chain q).size := Array.length_toList
                rw [List.mem_iff_getElem] at hcm
                obtain ⟨idx, hidx_l, rfl⟩ := hcm
                have hidx : idx < (chain q).size := by rw [← hlen_c]; exact hidx_l
                exact Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp
                  (Array.all_eq_true.mp hchain_sub idx hidx)))
            rw [htr]
            have hgram_ik := pd.gram i' k'
            rw [ite_eq_right hi'k'] at hgram_ik
            change ip X i' k' = pd.h 0 - (((chain q).toList.filter fun cm => hasEdge cm (edge i k)).map pd.h).sum
              at hgram_ik
            rw [hgram_ik]
            linear_combination pd.h 0 * hsP -
              (((chain q).toList.filter fun cm => hasEdge cm (edge i k)).map pd.h).sum * hsP
      have htot := foldl_rowValue_add vertices #[] g_gram
        (fun k => if hk : k < 5 then ip X i' ⟨k, hk⟩ * plucker gd.data ⟨k, hk⟩ j' else 0)
        y
        (fun r k hk => by
          have hk5 : k < 5 := List.mem_range.mp hk
          rw [dite_eq_left hk5]
          exact hstep_k r k hk)
      change rowValue (vertices.foldl g_gram #[]) y = 0
      rw [htot, rowValue_empty, zero_add]
      have hfin5 : (vertices.map (fun k => if hk : k < 5 then ip X i' ⟨k, hk⟩ * plucker gd.data ⟨k, hk⟩ j' else 0)).sum =
          ∑ k : Vertex, ip X i' k * plucker gd.data k j' := by
        rw [Fin.sum_univ_five, vertices_eq]
        simp; ring
      rw [hfin5]
      exact gd.gramKernel i' j'
    have hstress_row : ∀ trip ∈ triples, ∀ s ∈ exteriors trip.1 trip.2.1 trip.2.2,
        let terms := (variants trip.1 trip.2.1 trip.2.2).foldl (fun acc (t, e, sgn) =>
          ds.toList.foldl (fun acc2 dm =>
            if !hasEdge dm (edge t s) then acc2.push (z dm e, sgn) else acc2) acc) #[]
        rowValue (normalized terms) y = 0 := by
      intro ⟨i, j, k⟩ htrip s hs terms
      have htri_lt : ∀ x ∈ triples, x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 < 5 := by decide
      obtain ⟨hij, hjk, hk5⟩ := htri_lt (i, j, k) htrip
      have hext_spec : ∀ x ∈ triples, ∀ s ∈ exteriors x.1 x.2.1 x.2.2,
          s < 5 ∧ s ≠ x.1 ∧ s ≠ x.2.1 ∧ s ≠ x.2.2 := by decide
      obtain ⟨hs5, hsi, hsj, hsk⟩ := hext_spec (i, j, k) htrip s hs
      dsimp only at hij hjk hk5 hsi hsj hsk
      let i' : Vertex := ⟨i, by omega⟩
      let j' : Vertex := ⟨j, by omega⟩
      let k' : Vertex := ⟨k, hk5⟩
      let s' : Vertex := ⟨s, hs5⟩
      let G_max := deriv f ((List.range 10).foldl (fun acc e => max acc (edgeInner X e)) (-1))
      rw [rowValue_normalized]
      have hds_eval : ∀ (acc : Row) (t' : Vertex) (e : Edge) (sgn : ℤ),
          t' ≠ s' → e < 10 →
          rowValue (ds.toList.foldl (fun acc2 dm =>
            if !hasEdge dm (edge t'.val s) then acc2.push (z dm e, sgn) else acc2) acc) y =
          rowValue acc y + (sgn : ℝ) * P e * (stress f X t' s' / G_max) := by
        intro acc t' e sgn hts e_lt
        have hinner := foldl_rowValue_add ds.toList acc
          (fun acc2 dm => if !hasEdge dm (edge t'.val s) then acc2.push (z dm e, sgn) else acc2)
          (fun dm => if !hasEdge dm (edge t'.val s) then (sgn : ℝ) * (pd.v dm * P e) else 0)
          y
          (fun acc2 dm hdm => by
            by_cases hh : (!hasEdge dm (edge t'.val s)) = true
            · simp only [hh, ↓reduceIte, rowValue_push]
              rw [hy_z hdm e_lt]
            · simp [hh])
        rw [hinner]
        have hflt : ∀ (l : List Mask),
            (l.map (fun dm => if (!hasEdge dm (edge t'.val s)) = true then
              (sgn : ℝ) * (pd.v dm * P e) else 0)).sum =
            (sgn : ℝ) * P e * (((l.filter fun dm => !hasEdge dm (edge t'.val s)).map pd.v).sum) := by
          intro l
          induction l with
          | nil => simp
          | cons hd tl ih =>
              by_cases hh : (!hasEdge hd (edge t'.val s)) = true
              · simp only [List.map_cons, List.sum_cons, hh, ↓reduceIte, List.filter_cons_of_pos]
                rw [ih]; ring
              · have hhf : (!hasEdge hd (edge t'.val s)) = false := Bool.eq_false_iff.mpr hh
                rw [List.filter_cons]
                simp only [List.map_cons, List.sum_cons, hhf, Bool.false_eq_true, ↓reduceIte, zero_add]
                exact ih
        rw [hflt ds.toList]
        have htr := nodup_filter_sum_eq_of_support (sortedMasks_ds_props hms_sorted).2.1
          (sortedMasks_nodup hsm_chain) pd.v (fun dm => !hasEdge dm (edge t'.val s))
          (fun dm _ hvd => by
            have hpos : 0 < pd.v dm := lt_of_le_of_ne (pd.forceSupport dm).1 (Ne.symm hvd)
            exact Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp ((pd.forceSupport dm).2.mp hpos).1))
          (fun dm hdm hvd => by
            have hpos : 0 < pd.v dm := lt_of_le_of_ne (pd.forceSupport dm).1 (Ne.symm hvd)
            have hne_f : dm ≠ full := ((pd.forceSupport dm).2.mp hpos).2
            have hlen_c : (chain q).toList.length = (chain q).size := Array.length_toList
            rw [List.mem_iff_getElem] at hdm
            obtain ⟨idx, hidx_l, rfl⟩ := hdm
            have hidx : idx < (chain q).size := by rw [← hlen_c]; exact hidx_l
            have hmem_ms : (chain q)[idx] ∈ ms.toList := Array.mem_toList_iff.mpr
              (Array.contains_iff_mem.mp (Array.all_eq_true.mp hchain_sub idx hidx))
            exact Array.mem_toList_iff.mpr (Array.mem_filter.mpr ⟨Array.mem_toList_iff.mp hmem_ms,
              bne_iff_ne.mpr hne_f⟩))
        rw [htr, ← pd.force t' s' hts]
        have hst : stress f X t' s' = deriv f (ip X t' s') := by simp [stress, force, hts]
        rw [hst]
      dsimp only [terms, variants, List.foldl_cons, List.foldl_nil]
      have hij' : i' < j' := hij
      have hjk' : j' < k' := hjk
      have hik' : i' < k' := lt_trans hij' hjk'
      rw [hds_eval _ k' (edge i j) 1 (fun h => hsk (congrArg Fin.val h).symm)
            (edge_lt_ten i (by omega) j (by omega) hij.ne),
          hds_eval _ j' (edge i k) (-1) (fun h => hsj (congrArg Fin.val h).symm)
            (edge_lt_ten i (by omega) k hk5 (lt_trans hij hjk).ne),
          hds_eval #[] i' (edge j k) 1 (fun h => hsi (congrArg Fin.val h).symm)
            (edge_lt_ten j (by omega) k hk5 hjk.ne),
          rowValue_empty]
      dsimp only [P]
      rw [edgePlucker_lt gd.data hjk', edgePlucker_lt gd.data hik', edgePlucker_lt gd.data hij']
      have hcol := Solutions.Geometry.g11.columns f X gd i' j' k' s' hij' hjk'
      push_cast
      have hcomb : 0 + 1 * plucker gd.data j' k' * (stress f X i' s' / G_max) +
          -1 * plucker gd.data i' k' * (stress f X j' s' / G_max) +
          1 * plucker gd.data i' j' * (stress f X k' s' / G_max) =
        (plucker gd.data j' k' * stress f X i' s' - plucker gd.data i' k' * stress f X j' s' +
          plucker gd.data i' j' * stress f X k' s') / G_max := by ring
      rw [hcomb, hcol, zero_div]
    have hshared_row : ∀ e < 10,
        rowValue ((#[(x 0 e, -1)] : Row) ++ ds.map (fun dm => (z dm e, 1))) y = 0 := by
      intro e he10
      rw [rowValue_append, rowValue_singleton, hy_x h0_mem he10, pd.distanceEmpty]
      unfold rowValue
      simp only [Array.toList_map, List.map_map]
      have hmap_eq : List.map ((fun p : Entry => (p.2 : ℝ) * y p.1) ∘ fun dm => (z dm e, (1 : ℤ))) ds.toList =
          List.map (fun dm => P e * pd.v dm) ds.toList := by
        refine List.map_congr_left fun dm hdm => ?_
        simp only [Function.comp_apply, Int.cast_one, one_mul]
        rw [hy_z hdm he10]
        ring
      rw [hmap_eq, List.sum_map_mul_left]
      have htr := nodup_filter_sum_eq_of_support (sortedMasks_ds_props hms_sorted).2.1
        (sortedMasks_nodup hsm_chain) pd.v (fun _ => true)
        (fun dm _ hvd => by
          have hpos : 0 < pd.v dm := lt_of_le_of_ne (pd.forceSupport dm).1 (Ne.symm hvd)
          exact Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp ((pd.forceSupport dm).2.mp hpos).1))
        (fun dm hdm hvd => by
          have hpos : 0 < pd.v dm := lt_of_le_of_ne (pd.forceSupport dm).1 (Ne.symm hvd)
          have hne_f : dm ≠ full := ((pd.forceSupport dm).2.mp hpos).2
          have hlen_c : (chain q).toList.length = (chain q).size := Array.length_toList
          rw [List.mem_iff_getElem] at hdm
          obtain ⟨idx, hidx_l, rfl⟩ := hdm
          have hidx : idx < (chain q).size := by rw [← hlen_c]; exact hidx_l
          have hmem_ms : (chain q)[idx] ∈ ms.toList := Array.mem_toList_iff.mpr
            (Array.contains_iff_mem.mp (Array.all_eq_true.mp hchain_sub idx hidx))
          exact Array.mem_toList_iff.mpr (Array.mem_filter.mpr ⟨Array.mem_toList_iff.mp hmem_ms,
            bne_iff_ne.mpr hne_f⟩))
      simp only [List.filter_true] at htr
      rw [htr, pd.forceTotal]
      push_cast
      ring
    let eqs_gram := vertices.foldl (fun eqs i =>
      vertices.foldl (fun eqs2 j =>
        let terms := vertices.foldl (fun acc k =>
          if k != j then
            let s := sign k j
            let e := edge k j
            let acc := acc.push (x 0 e, s)
            if i != k then
              ms.toList.foldl (fun acc2 cm =>
                if hasEdge cm (edge i k) then acc2.push (x cm e, -s) else acc2) acc
            else acc
          else acc) #[]
        eqs2.push (normalized terms)) eqs) #[]
    have hgram_all : ∀ r ∈ eqs_gram.toList, rowValue r y = 0 := by
      refine foldl_preserve_forall vertices #[] _ (fun _ h => absurd h List.not_mem_nil) ?_
      intro acc i hi hacc
      refine foldl_preserve_forall vertices acc _ hacc ?_
      intro acc2 j hj hacc2 r hr
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr_acc | rfl
      · exact hacc2 r hr_acc
      · exact hgram_row i hi j hj
    have hinner_gram_eq : ∀ i j,
        Id.run (forIn vertices #[] fun k (terms : Row) =>
          if (k != j) = true then
            let s := sign k j
            let e := edge k j
            let terms := terms.push (x 0 e, s)
            if (i != k) = true then do
              let terms ← forIn ms terms fun cm (acc2 : Row) =>
                if hasEdge cm (edge i k) = true then pure (ForInStep.yield (acc2.push (x cm e, -s)))
                else pure (ForInStep.yield acc2)
              pure (ForInStep.yield terms)
            else pure (ForInStep.yield terms)
          else pure (ForInStep.yield terms)) =
        vertices.foldl (fun (acc : Row) k =>
          if k != j then
            let s := sign k j
            let e := edge k j
            let acc := acc.push (x 0 e, s)
            if i != k then
              ms.toList.foldl (fun (acc2 : Row) cm =>
                if hasEdge cm (edge i k) then acc2.push (x cm e, -s) else acc2) acc
            else acc
          else acc) #[] := by
      intro i j
      have hms_for : ∀ (init : Row) k s,
          Id.run (forIn ms init fun cm (acc2 : Row) =>
            if hasEdge cm (edge i k) = true then pure (ForInStep.yield (acc2.push (x cm (edge k j), -s)))
            else pure (ForInStep.yield acc2)) =
          ms.toList.foldl (fun (acc2 : Row) cm =>
            if hasEdge cm (edge i k) then acc2.push (x cm (edge k j), -s) else acc2) init := by
        intro init k s
        have heq_f : (fun cm (acc2 : Row) =>
            if hasEdge cm (edge i k) = true then (pure (ForInStep.yield (acc2.push (x cm (edge k j), -s))) : Id _)
            else pure (ForInStep.yield acc2)) =
          (fun cm (acc2 : Row) => pure (ForInStep.yield (if hasEdge cm (edge i k) then acc2.push (x cm (edge k j), -s) else acc2))) := by
          funext cm acc2; by_cases h : hasEdge cm (edge i k) = true <;> simp [h]
        rw [heq_f, forIn_array_yield]
      have heq_k : (fun k (terms : Row) =>
          if (k != j) = true then
            let s := sign k j
            let e := edge k j
            let terms := terms.push (x 0 e, s)
            if (i != k) = true then (do
              let terms ← forIn ms terms fun cm (acc2 : Row) =>
                if hasEdge cm (edge i k) = true then pure (ForInStep.yield (acc2.push (x cm e, -s)))
                else pure (ForInStep.yield acc2)
              pure (ForInStep.yield terms) : Id _)
            else pure (ForInStep.yield terms)
          else pure (ForInStep.yield terms)) =
        (fun k (terms : Row) => pure (ForInStep.yield (
          if k != j then
            let s := sign k j
            let e := edge k j
            let acc := terms.push (x 0 e, s)
            if i != k then
              ms.toList.foldl (fun (acc2 : Row) cm =>
                if hasEdge cm (edge i k) then acc2.push (x cm e, -s) else acc2) acc
            else acc
          else terms))) := by
        funext k terms
        by_cases hkj : (k != j) = true
        · by_cases hik : (i != k) = true
          · simp [hkj, hik, ← hms_for]; rfl
          · simp [hkj, hik]
        · simp [hkj]
      rw [heq_k, forIn_list_yield]
    have h1 : Id.run (forIn vertices #[] fun i (eqs : Array Row) => do
        let eqs2 ← forIn vertices eqs fun j (eqs2 : Array Row) =>
          let terms := Id.run (forIn vertices #[] fun k (terms : Row) =>
            if (k != j) = true then
              let s := sign k j
              let e := edge k j
              let terms := terms.push (x 0 e, s)
              if (i != k) = true then do
                let terms ← forIn ms terms fun cm (acc2 : Row) =>
                  if hasEdge cm (edge i k) = true then pure (ForInStep.yield (acc2.push (x cm e, -s)))
                  else pure (ForInStep.yield acc2)
                pure (ForInStep.yield terms)
              else pure (ForInStep.yield terms)
            else pure (ForInStep.yield terms))
          pure (ForInStep.yield (eqs2.push (normalized terms)))
        pure (ForInStep.yield eqs2)) = eqs_gram := by
      simp_rw [hinner_gram_eq]
      have hj_for : ∀ i (eqs : Array Row),
          Id.run (forIn vertices eqs fun j (eqs2 : Array Row) =>
            pure (ForInStep.yield (eqs2.push (normalized (vertices.foldl (fun (acc : Row) k =>
              if k != j then
                let s := sign k j
                let e := edge k j
                let acc := acc.push (x 0 e, s)
                if i != k then
                  ms.toList.foldl (fun (acc2 : Row) cm =>
                    if hasEdge cm (edge i k) then acc2.push (x cm e, -s) else acc2) acc
                else acc
              else acc) #[]))))) =
          vertices.foldl (fun (eqs2 : Array Row) j =>
            eqs2.push (normalized (vertices.foldl (fun (acc : Row) k =>
              if k != j then
                let s := sign k j
                let e := edge k j
                let acc := acc.push (x 0 e, s)
                if i != k then
                  ms.toList.foldl (fun (acc2 : Row) cm =>
                    if hasEdge cm (edge i k) then acc2.push (x cm e, -s) else acc2) acc
                else acc
              else acc) #[]))) eqs := fun _ _ => forIn_list_yield _ _ _
      change Id.run (forIn vertices #[] fun i (eqs : Array Row) =>
        pure (ForInStep.yield (Id.run (forIn vertices eqs fun j (eqs2 : Array Row) =>
          pure (ForInStep.yield (eqs2.push (normalized (vertices.foldl (fun (acc : Row) k =>
            if k != j then
              let s := sign k j
              let e := edge k j
              let acc := acc.push (x 0 e, s)
              if i != k then
                ms.toList.foldl (fun (acc2 : Row) cm =>
                  if hasEdge cm (edge i k) then acc2.push (x cm e, -s) else acc2) acc
              else acc
            else acc) #[])))))))) = eqs_gram
      simp_rw [hj_for]
      exact forIn_list_yield _ _ _
    by_cases hgo : (!m.gramOnly) = true
    · have heqs_eq : (twoSystem m).eqs =
          let eqs2 := triples.foldl (fun eqs (i, j, k) =>
            (exteriors i j k).foldl (fun eqs_s s =>
              let terms := (variants i j k).foldl (fun (acc : Row) (t, e, sgn) =>
                ds.toList.foldl (fun (acc2 : Row) dm =>
                  if !hasEdge dm (edge t s) then acc2.push (z dm e, sgn) else acc2) acc) #[]
              eqs_s.push (normalized terms)) eqs) eqs_gram
          (List.range 10).foldl (fun eqs e =>
            eqs.push ((#[(x 0 e, -1)] : Row) ++ ds.map (fun dm => (z dm e, 1)))) eqs2 := by
        unfold twoSystem
        simp only [hgo, ↓reduceIte]
        have hds_for : ∀ (init : Row) t s e sgn,
            Id.run (forIn ds init fun dm (acc2 : Row) =>
              if (!hasEdge dm (edge t s)) = true then pure (ForInStep.yield (acc2.push (z dm e, sgn)))
              else pure (ForInStep.yield acc2)) =
            ds.toList.foldl (fun (acc2 : Row) dm =>
              if !hasEdge dm (edge t s) then acc2.push (z dm e, sgn) else acc2) init := by
          intro init t s e sgn
          have hf_step : (fun dm (acc2 : Row) =>
              if (!hasEdge dm (edge t s)) = true then (pure (ForInStep.yield (acc2.push (z dm e, sgn))) : Id _)
              else pure (ForInStep.yield acc2)) =
            (fun dm (acc2 : Row) => pure (ForInStep.yield (if !hasEdge dm (edge t s) then acc2.push (z dm e, sgn) else acc2))) := by
            funext dm acc2; by_cases h : (!hasEdge dm (edge t s)) = true <;> simp [h]
          rw [hf_step, forIn_array_yield]
        have hvar_for : ∀ i j k s,
            Id.run (forIn (variants i j k) #[] fun (t, e, sgn) (acc : Row) => do
              let terms ← forIn ds acc fun dm (acc2 : Row) =>
                if (!hasEdge dm (edge t s)) = true then pure (ForInStep.yield (acc2.push (z dm e, sgn)))
                else pure (ForInStep.yield acc2)
              pure (ForInStep.yield terms)) =
            (variants i j k).foldl (fun (acc : Row) (t, e, sgn) =>
              ds.toList.foldl (fun (acc2 : Row) dm =>
                if !hasEdge dm (edge t s) then acc2.push (z dm e, sgn) else acc2) acc) #[] := by
          intro i j k s
          change Id.run (forIn (variants i j k) #[] fun p (acc : Row) =>
            pure (ForInStep.yield (Id.run (forIn ds acc fun dm (acc2 : Row) =>
              if (!hasEdge dm (edge p.1 s)) = true then pure (ForInStep.yield (acc2.push (z dm p.2.1, p.2.2)))
              else pure (ForInStep.yield acc2))))) = _
          simp_rw [hds_for]
          exact forIn_list_yield _ _ _
        change Id.run (do
          let s1 ← forIn vertices #[] fun i (eqs : Array Row) => do
            let eqs2 ← forIn vertices eqs fun j (eqs2 : Array Row) =>
              let terms := Id.run (forIn vertices #[] fun k (terms : Row) =>
                if (k != j) = true then
                  let s := sign k j
                  let e := edge k j
                  let terms := terms.push (x 0 e, s)
                  if (i != k) = true then do
                    let terms ← forIn ms terms fun cm (acc2 : Row) =>
                      if hasEdge cm (edge i k) = true then pure (ForInStep.yield (acc2.push (x cm e, -s)))
                      else pure (ForInStep.yield acc2)
                    pure (ForInStep.yield terms)
                  else pure (ForInStep.yield terms)
                else pure (ForInStep.yield terms))
              pure (ForInStep.yield (eqs2.push (normalized terms)))
            pure (ForInStep.yield eqs2)
          let s2 ← forIn triples s1 fun p (eqs : Array Row) =>
            pure (ForInStep.yield (Id.run (forIn (exteriors p.1 p.2.1 p.2.2) eqs fun s (eqs_s : Array Row) =>
              let terms := Id.run (forIn (variants p.1 p.2.1 p.2.2) #[] fun (t, e, sgn) (acc : Row) => do
                let terms ← forIn ds acc fun dm (acc2 : Row) =>
                  if (!hasEdge dm (edge t s)) = true then pure (ForInStep.yield (acc2.push (z dm e, sgn)))
                  else pure (ForInStep.yield acc2)
                pure (ForInStep.yield terms))
              pure (ForInStep.yield (eqs_s.push (normalized terms))))))
          let s3 ← forIn [:10] s2 fun e (eqs : Array Row) =>
            pure (ForInStep.yield (eqs.push ((#[(x 0 e, -1)] : Row) ++ ds.map (fun dm => (z dm e, 1)))))
          pure s3) = _
        simp_rw [hvar_for]
        have hext_for : ∀ (p : ℕ × ℕ × ℕ) (eqs : Array Row),
            Id.run (forIn (exteriors p.1 p.2.1 p.2.2) eqs fun s (eqs_s : Array Row) =>
              pure (ForInStep.yield (eqs_s.push (normalized ((variants p.1 p.2.1 p.2.2).foldl (fun (acc : Row) (t, e, sgn) =>
                ds.toList.foldl (fun (acc2 : Row) dm =>
                  if !hasEdge dm (edge t s) then acc2.push (z dm e, sgn) else acc2) acc) #[]))))) =
            (exteriors p.1 p.2.1 p.2.2).foldl (fun (eqs_s : Array Row) s =>
              eqs_s.push (normalized ((variants p.1 p.2.1 p.2.2).foldl (fun (acc : Row) (t, e, sgn) =>
                ds.toList.foldl (fun (acc2 : Row) dm =>
                  if !hasEdge dm (edge t s) then acc2.push (z dm e, sgn) else acc2) acc) #[]))) eqs :=
          fun _ _ => forIn_list_yield _ _ _
        simp_rw [hext_for]
        change Id.run (forIn [:10]
          (Id.run (forIn triples
            (Id.run (forIn vertices #[] fun i (eqs : Array Row) => do
              let eqs2 ← forIn vertices eqs fun j (eqs2 : Array Row) =>
                let terms := Id.run (forIn vertices #[] fun k (terms : Row) =>
                  if (k != j) = true then
                    let s := sign k j
                    let e := edge k j
                    let terms := terms.push (x 0 e, s)
                    if (i != k) = true then do
                      let terms ← forIn ms terms fun cm (acc2 : Row) =>
                        if hasEdge cm (edge i k) = true then pure (ForInStep.yield (acc2.push (x cm e, -s)))
                        else pure (ForInStep.yield acc2)
                      pure (ForInStep.yield terms)
                    else pure (ForInStep.yield terms)
                  else pure (ForInStep.yield terms))
                pure (ForInStep.yield (eqs2.push (normalized terms)))
              pure (ForInStep.yield eqs2)))
            fun p (eqs : Array Row) =>
              pure (ForInStep.yield ((exteriors p.1 p.2.1 p.2.2).foldl (fun (eqs_s : Array Row) s =>
                eqs_s.push (normalized ((variants p.1 p.2.1 p.2.2).foldl (fun (acc : Row) (t, e, sgn) =>
                  ds.toList.foldl (fun (acc2 : Row) dm =>
                    if !hasEdge dm (edge t s) then acc2.push (z dm e, sgn) else acc2) acc) #[]))) eqs))))
          fun e (eqs : Array Row) =>
            pure (ForInStep.yield (eqs.push ((#[(x 0 e, -1)] : Row) ++ ds.map (fun dm => (z dm e, 1)))))) = _
        rw [h1, forIn_list_yield, forIn_range_yield]
      rw [heqs_eq]
      refine foldl_preserve_forall (List.range 10) _ _ ?_ ?_
      · refine foldl_preserve_forall triples eqs_gram _ hgram_all ?_
        intro acc trip htrip hacc
        refine foldl_preserve_forall (exteriors trip.1 trip.2.1 trip.2.2) acc _ hacc ?_
        intro acc2 s hs hacc2 r hr
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hr
        rcases hr with hr_acc | rfl
        · exact hacc2 r hr_acc
        · exact hstress_row trip htrip s hs
      · intro acc e he hacc r hr
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hr
        rcases hr with hr_acc | rfl
        · exact hacc r hr_acc
        · exact hshared_row e (List.mem_range.mp he)
    · have heqs_eq : (twoSystem m).eqs = eqs_gram := by
        have hgo_f : (!m.gramOnly) = false := Bool.eq_false_iff.mpr hgo
        unfold twoSystem
        simp only [hgo_f, Bool.false_eq_true, ↓reduceIte]
        exact h1
      rw [heqs_eq]
      exact hgram_all
  · -- Part C: Inequality rows (`ineqs`)
    have hineqs_eq : (twoSystem m).ineqs =
        if m.geometry then
          (distanceRows ms m.contactNumerator m.contactDenominator).map fun row =>
            normalized (row.map fun (cm, e, k) => (x cm e, k))
        else #[] := by
      unfold twoSystem
      cases (!m.gramOnly) <;> rfl
    rw [hineqs_eq]
    by_cases hgeom : m.geometry = true
    · simp only [hgeom, ↓reduceIte, Array.toList_map, List.mem_map]
      have hle_tbp : energy f X ≤ energy f tbp := hout.1.2 tbp Solutions.Foundation.f1.tbpValid
      have hcontact_row : 0 ≤ (m.contactDenominator : ℝ) * pd.h full -
          ((m.contactDenominator - m.contactNumerator : ℕ) : ℝ) * pd.h 0 := by
        rcases Bool.or_eq_true_iff.mp hcut with h15 | h310
        · rcases Bool.and_eq_true_iff.mp h15 with ⟨hnum, hden⟩
          rw [beq_iff_eq.mp hnum, beq_iff_eq.mp hden]
          have hc5 := hContact5 f c X hf hc7 hout.1.1 hle_tbp
          have hp := prefix_contact_five_pos pd hreal hv_rank hc5
          norm_num
          linarith
        · rcases Bool.and_eq_true_iff.mp h310 with ⟨h12_cut, hden⟩
          rcases Bool.and_eq_true_iff.mp h12_cut with ⟨_, hnum⟩
          rw [beq_iff_eq.mp hnum, beq_iff_eq.mp hden]
          have hc10 := hContact10 f c X hf hc7 hout.1.1 hle_tbp
          have hp := prefix_contact_ten_pos pd hreal hv_rank hc10
          norm_num
          linarith
      rintro r ⟨dr, hdr_mem, rfl⟩
      rw [rowValue_normalized]
      obtain ⟨hvalid_dr, hor_dr⟩ := distanceRows_spec hf hc7 hout gd hreal hv_rank pd
        hms_sorted hchain_sub hcontact_row dr hdr_mem
      unfold rowValue
      simp only [Array.toList_map, List.map_map]
      have hmap_eq : List.map ((fun p : Entry => (p.2 : ℝ) * y p.1) ∘
            fun (cm, e, k) => (x cm e, k)) dr.toList =
          List.map (fun (cm, e, k) => (k : ℝ) * (pd.h cm * P e)) dr.toList := by
        refine List.map_congr_left fun ⟨cm, e, k⟩ ht => ?_
        obtain ⟨hcm, he10⟩ := hvalid_dr (cm, e, k) ht
        dsimp only at hcm he10
        simp only [Function.comp_apply]
        rw [hy_x hcm he10]
      rw [hmap_eq]
      rcases hor_dr with ⟨hall0, hpos_p⟩ | hpos_h
      · have hzero_h : List.map (fun (cm, e, k) => (k : ℝ) * (pd.h cm * P e)) dr.toList =
            List.map (fun (_, e, k) => (k : ℝ) * P e) dr.toList := by
          refine List.map_congr_left fun ⟨cm, e, k⟩ ht => ?_
          have hcm0 : cm = 0 := hall0 (cm, e, k) ht
          simp [hcm0, pd.distanceEmpty]
        rw [hzero_h]
        exact hpos_p
      · exact hpos_h
    · rw [ite_eq_right hgeom]
      intro r hr
      exact absurd hr List.not_mem_nil

/-- Conditional `B04` theorem (`TwoFactorLift`) over the registered `F-4`, `F-5`, and `F-13` contracts. -/
theorem b04_of (h5 : ContactBounds) (hf4 : FifthMomentBound) (hf13 : SixthMomentBound) :
    TwoFactorLift :=
  twoFactorLift_of_contact
    (fun f c X hf hc7 hX hle => h5.stronger hf4 hf13 f c X hf hc7 hX hle)
    (fun f c X hf ⟨n, hn, hc_pos⟩ hX hle => h5.weaker f c X hf ⟨n, by omega, hc_pos⟩ hX hle)

/-- Unconditional `B04` delivery (`TwoFactorLift`), closed directly via `F-5`'s uniform `3/16`
local contact bound (`3/16 < 1/5` and `3/16 < 3/10`). -/
theorem b04 : TwoFactorLift :=
  twoFactorLift_of_contact
    (fun _ _ _ hf ⟨n, hn, hc_pos⟩ hX hle i j hij =>
      (Solutions.Foundation.ContactProof.local_contact hf ⟨n, by omega, hc_pos⟩ hX hle i j hij).trans
        (by norm_num))
    (fun _ _ _ hf ⟨n, hn, hc_pos⟩ hX hle i j hij =>
      (Solutions.Foundation.ContactProof.local_contact hf ⟨n, by omega, hc_pos⟩ hX hle i j hij).trans
        (by norm_num))

end
end FivePointMonotone.Solutions.Orders
