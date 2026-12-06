import FivePointMonotone.Solutions.Orders.B08.Faces

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank

def coeff (i j k : ℕ) (c : Mask) : ℤ :=
  (if hasEdge c (edge j k) then 1 else 0) - (if hasEdge c (edge i k) then 1 else 0)

def nearTerm (ms : Array Mask) (s i j e : ℕ) (c : Mask) (r : Row) (d : Mask) :=
  (exteriors s i j).foldl (fun r k =>
    if !hasEdge d (edge k s) then put ms r c e d (coeff i j k c) else r) r

def nearRow (ms : Array Mask) (s i j e : ℕ) :=
  ms.foldl (fun r c => if c != 0 then (proper ms).foldl (nearTerm ms s i j e c) r else r) #[]

def nearRows (ms : Array Mask) (q : RankOrder) (init : Array Row) :=
  vertices.foldl (fun rs s => edges.foldl (fun rs (i,j) =>
    if i != s && j != s && q[edge s i]! == q[edge s j]! then
      (List.range 10).foldl (fun rs e => addRow rs (normalized (nearRow ms s i j e))) rs
    else rs) rs) init

lemma adjacent_ext (i j s : Vertex) (hij : i < j) (hi : i ≠ s) (hj : j ≠ s) :
    exteriors s i j = [(exteriors i j s)[0]!, (exteriors i j s)[1]!] := by
  revert i j s
  decide

lemma select_sum {α : Type} (l : List α) (p : α → Bool) (g : α → ℝ) :
    (l.map (fun a => if p a then g a else 0)).sum = ((l.filter p).map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [h,ih]

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)
namespace Lift
local notation "A" => scale (f := f) (X := X)

lemma sum_coeff (i j k : Vertex) (hi : i ≠ k) (hj : j ≠ k) :
    (m.allowed.toList.map fun c => (coeff i j k c : ℝ) * L.pre.h c).sum = ip X i k - ip X j k := by
  have aux (l : List Mask) :
      (l.map fun c => (coeff i j k c : ℝ) * L.pre.h c).sum =
        ((l.filter fun c => hasEdge c (edge j k)).map L.pre.h).sum -
        ((l.filter fun c => hasEdge c (edge i k)).map L.pre.h).sum := by
    induction l with
    | nil => simp
    | cons c l ih =>
      rw [List.map_cons,List.sum_cons,ih]
      cases ha : hasEdge c (edge j k) <;> cases hb : hasEdge c (edge i k) <;>
        simp [coeff,ha,hb] <;> ring
  rw [aux,L.gram _ _ hj,L.gram _ _ hi]
  ring

def part (i j s k : Vertex) (e : Edge) (c : Mask) :=
  (coeff i j k c : ℝ) * L.pre.h c * (L.P e * (force f X k s / A))

lemma part_sum (i j s k : Vertex) (hi : i ≠ k) (hj : j ≠ k) (e : Edge) :
    (m.allowed.toList.map (L.part i j s k e)).sum =
      (ip X i k - ip X j k) * (L.P e * (force f X k s / A)) := by
  unfold part
  rw [List.sum_map_mul_right,L.sum_coeff _ _ _ hi hj]

lemma near_term (δ : ℝ) (i j s u v : Vertex) (hu : u ≠ s) (hv : v ≠ s)
    (hs : exteriors s i j = [u.val,v.val]) {e : ℕ} (he : e < 10) (r : Row) (c : Mask) :
    rowValue ((proper m.allowed).foldl (nearTerm m.allowed s i j e c) r) (L.point δ) =
    rowValue r (L.point δ) + (L.part i j s u e c + L.part i j s v e c) := by
  let amt (k : Vertex) (d : Mask) :=
    (if !hasEdge d (edge k s) then L.pre.v d else 0) *
      (coeff i j k c * L.pre.h c * L.P e)
  have ha (k : Vertex) (hk : k ≠ s) : ((proper m.allowed).toList.map (amt k)).sum =
      L.part i j s k e c := by
    unfold amt part
    rw [List.sum_map_mul_right,select_sum,L.forces k s hk]
    ring
  rw [← Array.foldl_toList,total _ _ _ (fun d => amt u d + amt v d) ?_,
    List.sum_map_add,ha u hu,ha v hv]
  intro t d _
  rw [nearTerm,hs]
  simp only [List.foldl_cons,List.foldl_nil]
  cases h1 : hasEdge d (edge u s) <;> cases h2 : hasEdge d (edge v s) <;>
    simp [amt,h1,h2,L.eval_put _ _ _ he,coord] <;> ring

lemma near_ok (hx : Valid X) (hb : TangentBalance f X) (δ : ℝ) (i j s : Vertex)
    (hij : i < j) (hi : i ≠ s) (hj : j ≠ s) (h : rank q s i = rank q s j)
    {e : ℕ} (he : e < 10) : rowValue (nearRow m.allowed s i j e) (L.point δ) = 0 := by
  obtain ⟨π,h0,h1,h2,h3,h4⟩ := arrange i j s hij hi hj
  have hep : ip X (π 0) (π 1) = ip X (π 0) (π 2) := by
    rw [h0,h1,h2]
    exact ((ranks L.realises) _ _ _ _ hi.symm hj.symm).2.mp h
  have eq := Neighbors.balance hx hb π hep
  rw [h0,h1,h2] at eq
  have ext : exteriors s i j = [(π 3).val,(π 4).val] := by rw [h3,h4,adjacent_ext i j s hij hi hj]
  have hne (a b : Vertex) (hab : a ≠ b) : π a ≠ π b := π.injective.ne hab
  rw [nearRow,← Array.foldl_toList,total _ _ _
    (fun c => L.part i j s (π 3) e c + L.part i j s (π 4) e c) ?_,List.sum_map_add,
    L.part_sum _ _ _ _ (h1 ▸ hne 1 3 (by decide)) (h2 ▸ hne 2 3 (by decide)),
    L.part_sum _ _ _ _ (h1 ▸ hne 1 4 (by decide)) (h2 ▸ hne 2 4 (by decide)),val_empty]
  · linear_combination (L.P e / A) * eq
  · intro t c _
    by_cases hc : c = 0
    · subst c; simp [part,coeff,hasEdge]
    · rw [ite_eq_left (bne_iff_ne.mpr hc)]
      exact L.near_term δ i j s (π 3) (π 4) (h0 ▸ hne 3 0 (by decide)) (h0 ▸ hne 4 0 (by decide))
        ext he t c

lemma neighbors_ok (hx : Valid X) (hb : TangentBalance f X) (δ : ℝ) {rs : Array Row}
    (h : validRows (fun r => rowValue r (L.point δ) = 0) rs) :
    validRows (fun r => rowValue r (L.point δ) = 0) (nearRows m.allowed q rs) := by
  refine preserve _ _ _ ?_ h
  intro rows hr s hs
  obtain ⟨s,rfl⟩ := as_vertex hs
  refine preserve _ _ _ ?_ hr
  rintro rows hr ⟨a,b⟩ hab
  obtain ⟨hab,hb'⟩ := edge_bounds hab
  let i : Vertex := ⟨a,hab.trans hb'⟩
  let j : Vertex := ⟨b,hb'⟩
  dsimp only
  split
  · rename_i ht
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ht
    refine preserve _ _ _ ?_ hr
    intro rows hr e he
    apply added hr
    rw [Sparse.normalize]
    exact L.near_ok hx hb δ i j s hab (fun h => ht.1.1 (congrArg Fin.val h))
      (fun h => ht.1.2 (congrArg Fin.val h)) ht.2 (List.mem_range.mp he)
  · exact hr

end Lift

end
end FivePointMonotone.Solutions.Orders.Triple
