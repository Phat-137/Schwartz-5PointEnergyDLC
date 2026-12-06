import FivePointMonotone.Solutions.Orders.B08.Margins

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank

def later (i n : ℕ) := List.range' (i+1) (n-(i+1))

lemma later_iff {i n j : ℕ} : j ∈ later i n ↔ i < j ∧ j < n := by
  simp only [later,List.mem_range'_1]
  omega

def eachPair (ms : Array Mask) (init : Array Row) (step : Array Row → Mask → Mask → Array Row) :=
  let ds := proper ms
  (List.range ds.size).foldl (fun rs i =>
    let c := ds[i]!
    if c != 0 then (later i ds.size).foldl (fun rs j => step rs c ds[j]!) rs else rs) init

lemma eachPair_ok {ms : Array Mask} (hs : sortedMasks ms = true) {p : Row → Prop}
    {init : Array Row} (hi : validRows p init) (step : Array Row → Mask → Mask → Array Row)
    (h : ∀ rs, validRows p rs → ∀ c ∈ proper ms, ∀ d ∈ proper ms, c ≠ 0 → c < d →
      validRows p (step rs c d)) : validRows p (eachPair ms init step) := by
  refine preserve _ _ _ ?_ hi
  intro rs hr i hix
  have hi' := List.mem_range.mp hix
  dsimp only
  split
  · rename_i hc
    refine preserve _ _ _ ?_ hr
    intro rows h' j hj
    obtain ⟨hij,hj'⟩ := later_iff.mp hj
    exact h _ h' _ (by rw [getElem!_pos (proper ms) i hi']; exact Array.getElem_mem _)
      _ (by rw [getElem!_pos (proper ms) j hj']; exact Array.getElem_mem _)
      (bne_iff_ne.mp hc) (proper_inc hs hij hj')
  · exact hr

def compareRow (ms : Array Mask) (c d : Mask) (e : Edge) :=
  put ms (put ms #[] c e d 1) d e c (-1)

def weakRows (ms : Array Mask) (init : Array Row) :=
  eachPair ms init (fun rs c d => if subset c d then
    (List.range 10).foldl (fun rs e => addRow rs (compareRow ms c d e)) rs else rs)

def withSlack (ms : Array Mask) (r : Row) := r.push ((blocks (nested ms)).size,-1)

def capRows (ms : Array Mask) (init : Array Row) :=
  (List.range 10).foldl (fun rs e => (proper ms).foldl (fun rs d =>
    rs.push (withSlack ms (put ms (put ms #[] full e d 5) 0 e d (-4)))) rs) init

def strongRows (ms : Array Mask) (init : Array Row) :=
  eachPair ms (capRows ms init) (fun rs c d => (List.range 10).foldl
    (fun rs e => rs.push (withSlack ms (compareRow ms c d e))) rs)

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)
namespace Lift

def inequalities (δ : ℝ) := validRows (fun r => 0 ≤ rowValue r (L.point δ))

lemma eval_compare (δ : ℝ) (c d : Mask) {e : ℕ} (he : e < 10) :
    rowValue (compareRow m.allowed c d e) (L.point δ) = L.diff c d e := by
  rw [compareRow,L.eval_put _ _ _ he,L.eval_put _ _ _ he,val_empty]
  simp [diff,sub_eq_add_neg]

lemma weakRows_ok (B : Bounds f X) (δ : ℝ) {rs : Array Row} (h : L.inequalities δ rs) :
    L.inequalities δ (weakRows m.allowed rs) := by
  refine eachPair_ok L.sorted h _ ?_
  intro rows hr c _ d hd hn hlt
  split
  · refine preserve _ _ _ ?_ hr
    intro rows hr e he
    apply added hr
    have he' := List.mem_range.mp he
    have hf : d ≠ full := bne_iff_ne.mp (Array.mem_filter.mp hd).2
    rw [L.eval_compare _ _ _ he',L.factor]
    exact mul_nonneg (sub_nonneg.mpr (L.weak_cross B hn hf hlt)) (L.p_pos he').le
  · exact hr

def Room (δ : ℝ) : Prop :=
  ∀ a, m.strong = some a → ∀ d ∈ proper m.allowed, ∀ e < 10,
    δ ≤ L.cap d e ∧ ∀ c ∈ proper m.allowed, c ≠ 0 → c < d → δ ≤ L.diff c d e

lemma strongRows_ok {δ : ℝ} (room : L.Room δ) {a : ℕ} (ha : m.strong = some a)
    {rs : Array Row} (h : L.inequalities δ rs) : L.inequalities δ (strongRows m.allowed rs) := by
  have hcap : L.inequalities δ (capRows m.allowed rs) := by
    refine preserve _ _ _ ?_ h
    intro rows hr e he
    have he' := List.mem_range.mp he
    refine preserveA _ _ _ ?_ hr
    intro rows hr d hd
    apply inserted hr
    rw [withSlack,Sparse.push,L.slack,L.eval_put _ _ _ he',L.eval_put _ _ _ he',val_empty]
    have hh := (room a ha d hd e he').1
    unfold cap at hh
    norm_num
    linarith
  refine eachPair_ok L.sorted hcap _ ?_
  intro rows hr c hc d hd hn hlt
  refine preserve _ _ _ ?_ hr
  intro rows hr e he
  have he' := List.mem_range.mp he
  apply inserted hr
  rw [withSlack,Sparse.push,L.slack,L.eval_compare _ _ _ he']
  norm_num
  linarith [(room a ha d hd e he').2 c hc hn hlt]

end Lift

end
end FivePointMonotone.Solutions.Orders.Triple
