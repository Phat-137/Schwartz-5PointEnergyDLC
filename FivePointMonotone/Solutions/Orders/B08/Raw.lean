import FivePointMonotone.Solutions.Orders.B08.Planes

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank

def widthRow (ms : Array Mask) (e : ℕ) : DistanceRow :=
  #[(0,e,2)] ++ (ms.filter (· != 0)).map (fun c => (c,e,-1))

def boundsStep (ms : Array Mask) (rs : Array DistanceRow) (e : ℕ) :=
  ((rs.push (widthRow ms e)).push #[(full,e,5),(0,e,-4)]).push #[(0,e,1),(full,e,-1)]

def arm (i : ℕ) (w : ℕ → ℤ) : DistanceRow :=
  (vertices.filter (· != i)).toArray.map fun j => (0,edge i j,w j)

def radialStep (rs : Array DistanceRow) (i : ℕ) :=
  rs.push (arm i (sign i) ++ arm (i+1) (fun j => -sign (i+1) j))

def planeStep (rs : Array DistanceRow) (x : ℕ × ℕ × ℕ) :=
  let (i,j,k) := x
  rs.push (planeRow i j k)

lemma raw_eq (ms : Array Mask) : distanceRows ms 1 5 =
    triples.foldl planeStep ((List.range 4).foldl radialStep
      ((List.range 10).foldl (boundsStep ms) #[])) := by
  unfold planeStep radialStep boundsStep planeRow side
  simp [distanceRows,← List.range_eq_range',piece,arm,widthRow]

lemma storeGood {α : Type} {P : α → Prop} {rs : Array α} {x : α}
    (h : ∀ r ∈ rs, P r) (hx : P x) : ∀ r ∈ rs.push x, P r := by
  intro r hr
  rcases Array.mem_push.mp hr with hr|rfl
  · exact h _ hr
  · exact hx

lemma skipIndex (l : List ℕ) (i : ℕ) (u : ℕ → ℝ) :
    ((l.filter (· != i)).map u).sum = (l.map fun j => if j = i then 0 else u j).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    by_cases h : j = i <;> simp [h,ih]

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)
namespace Lift

lemma bound_ok (B : Bounds f X) {rs : Array DistanceRow} (h : ∀ r ∈ rs, L.Good r)
    (e : ℕ) (he : e < 10) : ∀ r ∈ boundsStep m.allowed rs e, L.Good r := by
  have hp := L.p_pos he
  apply storeGood
  · apply storeGood
    · apply storeGood h
      constructor
      · intro t ht
        simp only [widthRow,Array.toList_append,List.mem_append,Array.toList_map,Array.toList_filter,
          List.mem_map,List.mem_filter] at ht
        rcases ht with ht|⟨c,⟨hc,_⟩,rfl⟩
        · simp at ht; subst t; exact ⟨L.empty_allowed,he⟩
        · exact ⟨by simpa using hc,he⟩
      · have hw := mul_nonneg (sub_nonneg.mpr (L.width B).le) hp.le
        simp only [widthRow,cost,Array.toList_append,Array.toList_map,Array.toList_filter,
          List.map_append,List.map_map,Function.comp_def,price,Int.cast_neg,Int.cast_one,
          neg_one_mul,List.sum_append]
        have neg (l : List Mask) : (l.map fun x => -(L.pre.h x * L.P e)).sum =
            -(l.map L.pre.h).sum * L.P e := by
          induction l with
          | nil => simp
          | cons a l ih => rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons]; ring
        rw [neg]
        norm_num [price,L.pre.distanceEmpty]
        linarith
    · constructor
      · simp [Legal,L.full_allowed,L.empty_allowed,he]
      · have h' := mul_nonneg (sub_nonneg.mpr (L.contact B).1.le) hp.le
        norm_num [cost,price,L.pre.distanceEmpty]
        linarith
  · constructor
    · simp [Legal,L.full_allowed,L.empty_allowed,he]
    · have h' := mul_nonneg (sub_nonneg.mpr L.acute.le) hp.le
      norm_num [cost,price,L.pre.distanceEmpty]
      linarith

include L in
lemma legal_arm (i : Vertex) (w : ℕ → ℤ) : ∀ t ∈ (arm i w).toList, Legal m.allowed t := by
  intro t ht
  simp only [arm,Array.toList_map,List.mem_map,List.mem_filter] at ht
  obtain ⟨j,⟨hj,hne⟩,rfl⟩ := ht
  obtain ⟨j,rfl⟩ := as_vertex hj
  exact ⟨L.empty_allowed,edge_ok i j fun e => (bne_iff_ne.mp hne) (congrArg Fin.val e.symm)⟩

lemma arm_cost (i : Vertex) (w : ℕ → ℤ) (b : ℝ) (hw : ∀ j, (w j : ℝ) = sign i j * b) :
    L.cost (arm i w).toList = -L.gale.data.ξ i * b := by
  simp only [arm,cost,Array.toList_map,List.map_map,Function.comp_def]
  rw [skipIndex,← L.gale.xiFromP,Finset.sum_mul,← sum_vertices]
  congr 1
  apply List.map_congr_left
  intro j hj
  obtain ⟨j,rfl⟩ := as_vertex hj
  rw [vertex_val]
  by_cases h : i = j
  · subst j; simp [plucker,mul_comm]
  · rw [ite_eq_right (mt Fin.ext (Ne.symm h)),← L.signed i j h,price]
    simp only [hw,L.pre.distanceEmpty]
    ring

lemma radial_ok {rs : Array DistanceRow} (h : ∀ r ∈ rs, L.Good r)
    (j : ℕ) (hj : j < 4) : ∀ r ∈ radialStep rs j, L.Good r := by
  let a : Vertex := ⟨j,by omega⟩
  let b : Vertex := ⟨j+1,by omega⟩
  apply storeGood h
  change L.Good (arm a (sign a) ++ arm b (fun t => -sign b t))
  constructor
  · intro t ht
    rw [Array.toList_append,List.mem_append] at ht
    exact ht.elim (L.legal_arm a _ _) (L.legal_arm b _ _)
  · rw [Array.toList_append,show ∀ l r, L.cost (l ++ r) = L.cost l + L.cost r from
      fun l r => by simp [cost],L.arm_cost a _ 1 (by simp),L.arm_cost b _ (-1) (by simp)]
    linarith [L.gale.orderedXi (show a < b from Nat.lt_succ_self j)]

lemma raw_ok {c : ℕ → ℝ} (hf : SeriesData f c) (hp : PositiveAtLeast 7 c)
    (hm : OutsideMinimum f X) (B : Bounds f X) : ∀ r ∈ distanceRows m.allowed 1 5, L.Good r := by
  rw [raw_eq]
  let P := fun rs : Array DistanceRow => ∀ r ∈ rs, L.Good r
  have h0 : P ((List.range 10).foldl (boundsStep m.allowed) #[]) :=
    preserve P _ _ (fun _ h e he => L.bound_ok B h e (List.mem_range.mp he)) (by simp [P])
  have h1 := preserve P (List.range 4) radialStep
    (fun _ h e he => L.radial_ok h e (List.mem_range.mp he)) h0
  refine preserve P _ _ ?_ h1
  rintro rs h ⟨i,j,k⟩ ht
  obtain ⟨i,j,k,rfl,rfl,rfl,hij,hjk⟩ := as_triple ht
  exact storeGood h (L.plane_ok hf hp hm i j k hij hjk)

end Lift

end
end FivePointMonotone.Solutions.Orders.Triple
