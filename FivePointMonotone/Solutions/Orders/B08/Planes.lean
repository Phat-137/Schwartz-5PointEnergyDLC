import FivePointMonotone.Solutions.Orders.B08.Distance
import FivePointMonotone.Solutions.Orders.B08.Columns

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank

lemma parity_real (n : ℕ) : (parity n : ℝ) = (-1 : ℝ)^n := by
  conv => rhs; rw [← Nat.mod_add_div n 2,pow_add,pow_mul]
  have h : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases h with h|h <;> norm_num [parity,h]

def piece (i j k a b c : ℕ) (w : ℤ) : Term :=
  let xs := exteriors a b c
  let inv := (if a>b then 1 else 0) + (if a>c then 1 else 0) + (if b>c then 1 else 0)
  (0,edge xs[0]! xs[1]!,parity (a+b+c+inv) * (-parity (i+j+k)) * w)

def side (i j k : ℕ) (r : DistanceRow) (s : ℕ) :=
  ((r.push (piece i j k j k s 1)).push (piece i j k i k s (-1))).push (piece i j k i j s 1)

def planeRow (i j k : ℕ) := (exteriors i j k).foldl (side i j k) #[]

lemma outs (a b c : Vertex) :
    ∃ u v : Vertex, u < v ∧ (remaining a b c).getD 0 0 = u ∧
      (remaining a b c).getD 1 0 = v ∧ (exteriors a b c)[0]! = u.val ∧
      (exteriors a b c)[1]! = v.val := by
  revert a b c
  decide

lemma outside (i j k : Vertex) (h : i < j) (h' : j < k) :
    ∃ u v : Vertex, remaining i j k = [u,v] ∧ exteriors i j k = [u.val,v.val] := by
  revert i j k
  decide

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)
namespace Lift

include L in
lemma empty_allowed : 0 ∈ m.allowed := L.allowed _ (zero_mem q)

include L in
lemma full_allowed : full ∈ m.allowed := L.allowed _ (active.mpr ⟨_,by omega,last_cut L.levels⟩)

include L in
lemma piece_ok (i j k a b c : Vertex) (w : ℤ) : Legal m.allowed (piece i j k a b c w) := by
  obtain ⟨u,v,huv,_,_,hu,hv⟩ := outs a b c
  simp only [Legal,piece,hu,hv]
  exact ⟨L.empty_allowed,edge_ok _ _ huv.ne⟩

lemma price_piece (i j k a b c : Vertex) (w : ℤ) :
    L.price (piece i j k a b c w) =
    (-(-1 : ℝ)^(i.val+j.val+k.val)) * w * signedComplement L.gale.data a b c := by
  obtain ⟨u,v,huv,h₀,h₁,hu,hv⟩ := outs a b c
  simp only [price,piece,Int.cast_mul,Int.cast_neg,parity_real,L.pre.distanceEmpty,hu,hv,
    L.p_ordered _ _ huv,signedComplement,h₀,h₁,permutationSign]
  rw [pow_add (-1 : ℝ) (a.val+b.val+c.val)]
  simp only [gt_iff_lt,Fin.lt_def]
  ring

lemma side_cost (i j k s : Vertex) (r : DistanceRow) :
    L.cost (side i j k r s).toList = L.cost r.toList +
      -(-1 : ℝ)^(i.val+j.val+k.val) *
      (signedComplement L.gale.data j k s - signedComplement L.gale.data i k s +
        signedComplement L.gale.data i j s) := by
  simp [side,cost,L.price_piece]
  ring

include L in
lemma side_ok (i j k s : Vertex) {r : DistanceRow} (hr : ∀ t ∈ r.toList, Legal m.allowed t) :
    ∀ t ∈ (side i j k r s).toList, Legal m.allowed t := by
  intro t ht
  simp only [side,Array.toList_push,List.mem_append,List.mem_singleton] at ht
  rcases ht with ((ht|rfl)|rfl)|rfl
  · exact hr _ ht
  all_goals apply L.piece_ok

lemma plane_ok {c : ℕ → ℝ} (hf : SeriesData f c) (hp : PositiveAtLeast 7 c)
    (hm : OutsideMinimum f X) (i j k : Vertex) (h : i < j) (h' : j < k) :
    L.Good (planeRow i j k) := by
  obtain ⟨u,v,huv,he⟩ := outside i j k h h'
  have H := g11.plane _ _ _ L.gale hf hp hm _ _ _ h h'
  rw [huv] at H
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at H
  rw [planeRow,he]
  simp only [List.foldl_cons,List.foldl_nil]
  refine ⟨L.side_ok _ _ _ v (L.side_ok _ _ _ u (by simp)),?_⟩
  rw [L.side_cost,L.side_cost,show L.cost #[].toList = 0 by simp [cost]]
  exact le_of_lt (by convert H using 1; ring)

end Lift

end
end FivePointMonotone.Solutions.Orders.Triple
