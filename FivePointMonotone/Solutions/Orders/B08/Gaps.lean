import FivePointMonotone.Solutions.Orders.B08.Fold

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank

lemma cut_lt {q : RankOrder} (hs : sortedMasks (chain q) = true)
    {n k : ℕ} (hn : n < k) (hk : k < q.foldl max 0 + 2) : cut q n < cut q k := by
  have h := inc hs hn (by simpa [chain_eq] using hk)
  simpa [chain_eq,hk,hn.trans hk] using h

lemma rank_hit {q : RankOrder} (hs : sortedMasks (chain q) = true)
    {n : ℕ} (hn : n ≤ q.foldl max 0) : ∃ e < 10, q[e]! = n := by
  have h : cut q n < cut q (n+1) := cut_lt hs (by omega) (by omega)
  by_contra! he
  apply h.ne
  apply Nat.eq_of_testBit_eq
  intro e
  apply Bool.eq_iff_iff.mpr
  rw [cut_bit,cut_bit]
  have hn' : e < 10 → q[e]! ≠ n := he e
  omega

/-- Subtracting two adjacent tails picks out exactly one increment. -/
lemma isolate {l : List Mask} (hl : l.Nodup) {c : Mask} (hc : c ∈ l)
    (u : Mask → ℝ) (p r : Mask → Bool) (h : ∀ a ∈ l, p a = true ↔ a = c ∨ r a = true)
    (hr : r c ≠ true) :
    ((l.filter p).map u).sum = u c + ((l.filter r).map u).sum := by
  rw [← List.sum_toFinset u (hl.filter p),← List.sum_toFinset u (hl.filter r)]
  have hset : (l.filter p).toFinset = insert c (l.filter r).toFinset := by
    ext a
    by_cases ha : a ∈ l
    · simp [ha,h a ha]
    · have ne : a ≠ c := by rintro rfl; contradiction
      simp [ha,ne]
  rw [hset,Finset.sum_insert (by simp [hr])]

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)

namespace Lift
local notation "A" => scale (f := f) (X := X)

lemma gram_edge {e : ℕ} (he : e < 10) :
    (((chain q).toList.filter fun a => hasEdge a e).map L.pre.h).sum = 1 - edgeInner X e := by
  have h := L.gram _ _ (ends he).1.ne
  rw [(ends he).2,L.sum_h] at h
  exact h

lemma force_edge {e : ℕ} (he : e < 10) :
    (((chain q).toList.filter fun a => !hasEdge a e).map L.pre.v).sum =
      deriv f (edgeInner X e) / A := by
  have h := L.forces _ _ (ends he).1.ne
  rw [(ends he).2,L.sum_v] at h
  exact h

lemma adjacent {n e b : ℕ} (hn : n+1 ≤ q.foldl max 0)
    (he : e < 10) (hre : q[e]! = n) (hb : b < 10) (hrb : q[b]! = n+1) :
    L.pre.h (cut q (n+1)) = edgeInner X b - edgeInner X e ∧
    L.pre.v (cut q (n+1)) = (deriv f (edgeInner X b) - deriv f (edgeInner X e)) / A := by
  have hm : cut q (n+1) ∈ (chain q).toList := by simpa using (active (q := q) (c := cut q (n+1))).mpr ⟨n+1,by omega,rfl⟩
  have eq (k : ℕ) (hk : k < q.foldl max 0 + 2) : cut q k = cut q (n+1) ↔ k = n+1 := by
    refine ⟨fun h => ?_,fun h => by rw [h]⟩
    rcases lt_trichotomy k (n+1) with hl|hl|hl
    · exact ((cut_lt L.levels hl (by omega)).ne h).elim
    · exact hl
    · exact ((cut_lt L.levels hl hk).ne h.symm).elim
  constructor
  · have h := isolate L.uniq hm L.pre.h (fun a => hasEdge a e) (fun a => hasEdge a b)
      (by
        intro a ha
        obtain ⟨k,hk,rfl⟩ := active.mp (show a ∈ chain q by simpa using ha)
        simp only [hasEdge,cut_bit,eq k hk]
        omega)
      (by simp [hasEdge,cut_bit,hrb])
    rw [L.gram_edge he,L.gram_edge hb] at h
    linarith
  · have h := isolate L.uniq hm L.pre.v (fun a => !hasEdge a b) (fun a => !hasEdge a e)
      (by
        intro a ha
        obtain ⟨k,hk,rfl⟩ := active.mp (show a ∈ chain q by simpa using ha)
        have neg (i : ℕ) : (!hasEdge (cut q k) i) = true ↔ ¬ (i < 10 ∧ q[i]! < k) := by
          rw [← cut_bit]; unfold hasEdge; cases (cut q k).testBit i <;> simp
        rw [neg,neg,eq k hk]
        omega)
      (by simp [hasEdge,cut_bit,hre,he])
    rw [L.force_edge hb,L.force_edge he] at h
    rw [sub_div]
    linarith

lemma lowest {e : ℕ} (he : e < 10) (hr : q[e]! = 0) :
    ((m.allowed.toList.filter (· != 0)).map L.pre.h).sum = 1 - edgeInner X e ∧
    L.pre.v 0 = deriv f (edgeInner X e) / A := by
  have bit (a : Mask) (ha : a ∈ (chain q).toList) : hasEdge a e = (a != 0) := by
    obtain ⟨n,hn,rfl⟩ := active.mp (show a ∈ chain q by simpa using ha)
    cases n with
    | zero => simp [cut,hasEdge]
    | succ n =>
      have h := cut_lt L.levels (show 0 < n+1 by omega) hn
      rw [show cut q 0 = 0 from rfl] at h
      exact ((cut_bit q (n+1) e).mpr ⟨he,by omega⟩).trans (bne_iff_ne.mpr h.ne').symm
  constructor
  · rw [L.sum_h,← L.gram_edge he,List.filter_congr (fun a ha => (bit a ha).symm)]
  · have h := isolate L.uniq (show 0 ∈ (chain q).toList by simpa using zero_mem q) L.pre.v
      (fun a => !hasEdge a e) (fun _ => false) (by intro a ha; simp [bit a ha]) (by simp)
    rw [L.force_edge he] at h
    simpa using h.symm

lemma highest {e : ℕ} (he : e < 10) (hr : q[e]! = q.foldl max 0) :
    L.pre.h full = 1 - edgeInner X e := by
  have hf : full ∈ chain q := active.mpr ⟨_,by omega,last_cut L.levels⟩
  have h := isolate L.uniq (show full ∈ (chain q).toList by simpa using hf) L.pre.h (fun a => hasEdge a e)
    (fun _ => false) (by
      intro a ha
      obtain ⟨n,hn,rfl⟩ := active.mp (show a ∈ chain q by simpa using ha)
      simp only [hasEdge,cut_bit,hr,he,true_and,Bool.false_eq_true,or_false]
      by_cases hn' : n = q.foldl max 0 + 1
      · rw [hn',last_cut L.levels]; simp
      · have hl := cut_lt L.levels (show n < q.foldl max 0 + 1 by omega) (by omega)
        rw [last_cut L.levels] at hl
        exact iff_of_false (by omega) hl.ne) (by simp)
  rw [L.gram_edge he] at h
  simpa using h.symm

end Lift

end
end FivePointMonotone.Solutions.Orders.Triple
