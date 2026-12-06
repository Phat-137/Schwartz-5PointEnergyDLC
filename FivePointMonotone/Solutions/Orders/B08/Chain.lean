import FivePointMonotone.Solutions.Orders.B08.Index
import FivePointMonotone.Solutions.Orders.B03

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank

lemma inc {a : Array Mask} (ha : sortedMasks a = true) {i j : ℕ} (h : i < j)
    (hj : j < a.size) : a[i]! < a[j]! := by
  simp only [sortedMasks,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ha
  induction j with
  | zero => omega
  | succ j ih =>
    have hs := ha.1.1 j (by omega)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hl
    · exact hs
    · exact lt_trans (ih hl (by omega)) hs

lemma increasing {a : Array Mask} (ha : sortedMasks a = true) : a.toList.Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  simp only [Array.length_toList,Array.getElem_toList]
  intro i j hi hj h
  simpa only [getElem!_pos a i hi,getElem!_pos a j hj] using inc ha h hj

lemma proper_inc {a : Array Mask} (ha : sortedMasks a = true) {i j : ℕ} (h : i < j)
    (hj : j < (proper a).size) : (proper a)[i]! < (proper a)[j]! := by
  have hp : (proper a).toList.Pairwise (· < ·) := by
    rw [proper,Array.toList_filter]
    exact (increasing ha).filter _
  rw [List.pairwise_iff_getElem] at hp
  simp only [Array.length_toList,Array.getElem_toList] at hp
  rw [getElem!_pos (proper a) i (h.trans hj),getElem!_pos (proper a) j hj]
  exact hp _ _ _ _ h

lemma active {q : RankOrder} {c : Mask} :
    c ∈ chain q ↔ ∃ n < q.foldl max 0 + 2, cut q n = c := by simp [chain_eq]

lemma cut_subset (q : RankOrder) {n k : ℕ} (h : n ≤ k) :
    subset (cut q n) (cut q k) = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,cut_bit,cut_bit]
  omega

lemma cut_mono (q : RankOrder) : Monotone (cut q) := by
  intro n k h
  apply Nat.le_of_testBit
  intro i hi
  rw [cut_bit] at hi ⊢
  exact ⟨hi.1,hi.2.trans_le h⟩

lemma comparable {q : RankOrder} {c d : Mask} (hc : c ∈ chain q) (hd : d ∈ chain q) :
    (subset c d || subset d c) = true := by
  obtain ⟨i,_,rfl⟩ := active.mp hc
  obtain ⟨j,_,rfl⟩ := active.mp hd
  rw [Bool.or_eq_true]
  exact (le_total i j).imp (cut_subset q) (cut_subset q)

lemma zero_mem (q : RankOrder) : 0 ∈ chain q := active.mpr ⟨0,by omega,rfl⟩

lemma last_cut {q : RankOrder} (hs : sortedMasks (chain q) = true) :
    cut q (q.foldl max 0 + 1) = full := by
  simp only [sortedMasks,Bool.and_eq_true,beq_iff_eq] at hs
  have h := hs.2
  rw [Array.back?_eq_getElem?,chain_eq] at h
  simpa [Nat.add_assoc] using h

/-- The input data with the two boolean checks unpacked. -/
structure Lift (f : ℝ → ℝ) (X : Config) (q : RankOrder) (m : Model) where
  gale : OrderedGaleData f X
  realises : Realizes X q
  pre : PrefixData (deriv f) X q
  sorted : sortedMasks m.allowed = true
  levels : sortedMasks (chain q) = true
  allowed : ∀ c ∈ chain q, c ∈ m.allowed
  fixed : ∀ rs, m.fixed = some rs → q = rs
  strong : ∀ a, m.strong = some a → chain q = m.allowed

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)

theorem makeLift (d : OrderedGaleData f X) (hr : Realizes X q) (u : PrefixData (deriv f) X q)
    (ha : approvedModel m = true) (hs : supportedClaim m q = true) : Nonempty (Lift f X q m) := by
  simp only [approvedModel,validModel,Bool.and_eq_true] at ha
  simp only [supportedClaim,validRank,Bool.and_eq_true,Array.all_eq_true,Array.contains_iff_mem] at hs
  refine ⟨⟨d,hr,u,ha.1.1.1.1.1,hs.1.1.2,?_,?_,?_⟩⟩
  · intro c hc
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hc
    exact hs.1.2 i hi
  · intro rs h
    simpa [h] using hs.2
  · intro a h
    have hf := ha.1.1.2
    have hh := hs.2
    cases e : m.fixed with
    | none => simp [e,h] at hf
    | some r =>
      have eq : q = r := by simpa [e] using hh
      rw [eq]
      simp [e,h] at hf
      exact hf.2

lemma same_sum {a b : List Mask} (ha : a.Nodup) (hb : b.Nodup)
    (u : Mask → ℝ) (h : ∀ c, u c ≠ 0 → (c ∈ a ↔ c ∈ b)) :
    (a.map u).sum = (b.map u).sum := by
  rw [← List.sum_toFinset u ha,← List.sum_toFinset u hb]
  trans ∑ i ∈ a.toFinset ∪ b.toFinset, u i
  · apply Finset.sum_subset Finset.subset_union_left
    intro c hc hn
    by_contra hne
    simp [h c hne] at hn hc
    exact hn hc
  · symm
    apply Finset.sum_subset Finset.subset_union_right
    intro c hc hn
    by_contra hne
    simp [h c hne] at hn hc
    exact hn hc

namespace Lift

lemma hpos (c : Mask) : 0 < L.pre.h c ↔ c ∈ chain q := by
  simpa using (L.pre.distanceSupport c).2

lemma vpos (c : Mask) : 0 < L.pre.v c ↔ c ∈ chain q ∧ c ≠ full := by
  simpa using (L.pre.forceSupport c).2

lemma live {c d : Mask} (hc : L.pre.h c ≠ 0) (hd : L.pre.v d ≠ 0) :
    (c,d) ∈ nested m.allowed := by
  have h := (L.hpos c).mp (lt_of_le_of_ne (L.pre.distanceSupport c).1 (Ne.symm hc))
  have k := (L.vpos d).mp (lt_of_le_of_ne (L.pre.forceSupport d).1 (Ne.symm hd))
  exact mem_nested.mpr ⟨L.allowed _ h,Array.mem_filter.mpr
    ⟨L.allowed _ k.1,bne_iff_ne.mpr k.2⟩,comparable h k.1⟩

include L in
lemma nodup : m.allowed.toList.Nodup := (increasing L.sorted).imp (fun h => ne_of_lt h)
include L in
lemma uniq : (chain q).toList.Nodup := (increasing L.levels).imp (fun h => ne_of_lt h)

lemma sum_h (p : Mask → Bool) :
    ((m.allowed.toList.filter p).map L.pre.h).sum =
      (((chain q).toList.filter p).map L.pre.h).sum := by
  apply same_sum (L.nodup.filter p) (L.uniq.filter p)
  intro c hc
  have h := (L.hpos c).mp (lt_of_le_of_ne (L.pre.distanceSupport c).1 (Ne.symm hc))
  simp [h,L.allowed c h]

lemma sum_v (p : Mask → Bool) :
    (((proper m.allowed).toList.filter p).map L.pre.v).sum =
      (((chain q).toList.filter p).map L.pre.v).sum := by
  rw [proper,Array.toList_filter]
  apply same_sum ((L.nodup.filter _).filter p) (L.uniq.filter p)
  intro c hc
  have h := (L.vpos c).mp (lt_of_le_of_ne (L.pre.forceSupport c).1 (Ne.symm hc))
  simp [h.1,h.2,L.allowed c h.1]

end Lift

end
end FivePointMonotone.Solutions.Orders.Triple
