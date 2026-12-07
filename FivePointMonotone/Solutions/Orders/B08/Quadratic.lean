import FivePointMonotone.Solutions.Orders.B08.Equations

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank

/-! ## The Gram quadratic form -/

section
open scoped Matrix

def weights (z : List ℤ) := edges.toArray.map fun (i,j) => 2*z[i]!*z[j]!

def tally (w : Array ℤ) (c : Mask) : ℤ :=
  (List.range 10).foldl (fun acc j => if hasEdge c j then acc + w[j]! else acc) 0

def quadRow (ms : Array Mask) (z : List ℤ) (e : Edge) (d : Mask) :=
  ms.foldl (fun r c => if c != 0 then put ms r c e d (-tally (weights z) c) else r)
    (put ms #[] 0 e d (z.sum*z.sum))

def vectors : List (List ℤ) :=
  (List.range 5).foldl (fun acc _ => acc.flatMap fun l => ([-1,0,1] : List ℤ).map
    fun z => l ++ [z]) [[]]

def useVector (quad : ℕ) (z : List ℤ) :=
  let active := z.filter (· != 0)
  active.length >= 2 && active[0]! > 0 && (quad != 1 || active.length <= 3)

def quadRows (ms : Array Mask) (quad : ℕ) (init : Array Row) :=
  if quad > 0 then vectors.foldl (fun rs z => if useVector quad z then
    (List.range 10).foldl (fun rs e => (proper ms).foldl (fun rs d =>
      addRow rs (normalized (quadRow ms z e d))) rs) rs else rs) init
  else init

lemma size_vector {z : List ℤ} (hz : z ∈ vectors) : z.length = 5 := by
  let vs (n : ℕ) := (List.range n).foldl (fun acc _ => acc.flatMap fun l =>
    ([-1,0,1] : List ℤ).map fun t => l ++ [t]) [[]]
  suffices h : ∀ n, ∀ x ∈ vs n, x.length = n from h 5 z hz
  intro n
  induction n with
  | zero => simp [vs]
  | succ n ih =>
    intro x hx
    unfold vs at hx
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,List.mem_flatMap] at hx
    obtain ⟨l,hl,ht⟩ := hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
    simp [ih l hl]

lemma tally_cast (w : Array ℤ) (c : Mask) :
    (tally w c : ℝ) =
      ((List.range 10).map fun j => if hasEdge c j then (w[j]! : ℝ) else 0).sum := by
  have aux (l : List ℕ) (x : ℤ) :
      ((l.foldl (fun acc j => if hasEdge c j then acc + w[j]! else acc) x : ℤ) : ℝ) =
        x + (l.map fun j => if hasEdge c j then (w[j]! : ℝ) else 0).sum := by
    induction l generalizing x with
    | nil => simp
    | cons a l ih =>
      rw [List.foldl_cons,ih]
      cases h : hasEdge c a <;> simp [h,add_assoc]
  simpa [tally] using aux (List.range 10) 0

lemma sum_five (z : List ℤ) (hz : z.length = 5) :
    z.sum = z[0]! + z[1]! + z[2]! + z[3]! + z[4]! := by
  have eq : z = [z[0]!,z[1]!,z[2]!,z[3]!,z[4]!] := by
    apply List.ext_getElem (by simp [hz])
    intro i hi _
    rw [hz] at hi
    interval_cases i <;> simp [hz]
  calc
    _ = _ := congrArg List.sum eq
    _ = _ := by simp [add_assoc]

lemma pair_expansion (X : Config) (u : Vertex → ℝ) :
    0 ≤ ∑ i, ∑ j, u i * (u j * ip X j i) := by
  have h : 0 ≤ (weightedSum X u) ⬝ᵥ (weightedSum X u) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  simp only [weightedSum,sum_dotProduct,smul_dotProduct,dotProduct_sum,dotProduct_smul,
    smul_eq_mul,Finset.mul_sum] at h
  exact h

set_option maxHeartbeats 600000 in
lemma nonneg_form {X : Config} (hx : OnSphere X) (z : List ℤ) (hz : z.length = 5) :
    0 ≤ (z.sum : ℝ)^2 - ((List.range 10).map
      fun e => (1 - edgeInner X e) * ((weights z)[e]! : ℝ)).sum := by
  let u : Vertex → ℝ := fun i => z[i.val]!
  have exp := pair_expansion X u
  rw [sum_five z hz]
  have form (e : ℕ) (he : e < 10) : (weights z)[e]! = 2*z[edges[e]!.1]!*z[edges[e]!.2]! := by
    have h : e < edges.length := he
    have hw : e < (weights z).size := by simpa [weights] using h
    rw [getElem!_pos (weights z) e hw,getElem!_pos edges e h]
    simp [weights]
  have step : ((List.range 10).map fun e => (1-edgeInner X e) * ((weights z)[e]! : ℝ)) =
      [((1 : ℝ)-ip X 0 1) * (((2 : ℤ)*z[0]!*z[1]! : ℤ) : ℝ),
       ((1 : ℝ)-ip X 0 2) * (((2 : ℤ)*z[0]!*z[2]! : ℤ) : ℝ),
       ((1 : ℝ)-ip X 0 3) * (((2 : ℤ)*z[0]!*z[3]! : ℤ) : ℝ),
       ((1 : ℝ)-ip X 0 4) * (((2 : ℤ)*z[0]!*z[4]! : ℤ) : ℝ),
       ((1 : ℝ)-ip X 1 2) * (((2 : ℤ)*z[1]!*z[2]! : ℤ) : ℝ),
       ((1 : ℝ)-ip X 1 3) * (((2 : ℤ)*z[1]!*z[3]! : ℤ) : ℝ),
       ((1 : ℝ)-ip X 1 4) * (((2 : ℤ)*z[1]!*z[4]! : ℤ) : ℝ),
       ((1 : ℝ)-ip X 2 3) * (((2 : ℤ)*z[2]!*z[3]! : ℤ) : ℝ),
       ((1 : ℝ)-ip X 2 4) * (((2 : ℤ)*z[2]!*z[4]! : ℤ) : ℝ),
       ((1 : ℝ)-ip X 3 4) * (((2 : ℤ)*z[3]!*z[4]! : ℤ) : ℝ)] := by
    trans (List.range 10).map fun e => (1 - edgeInner X e) *
      ((2*z[edges[e]!.1]!*z[edges[e]!.2]! : ℤ) : ℝ)
    · apply List.map_congr_left
      intro e he
      rw [form e (List.mem_range.mp he)]
    · rfl
  rw [step]
  have diag (i) : ip X i i = 1 := hx i
  simp only [Fin.sum_univ_five,diag,Neighbors.sym X 1 0,
    Neighbors.sym X 2 0,
    Neighbors.sym X 3 0,
    Neighbors.sym X 4 0,
    Neighbors.sym X 2 1,
    Neighbors.sym X 3 1,
    Neighbors.sym X 4 1,
    Neighbors.sym X 3 2,
    Neighbors.sym X 4 2,
    Neighbors.sym X 4 3,u,Fin.val_zero,Fin.val_one] at exp
  convert exp using 1
  simp only [List.sum_cons,List.sum_nil,Int.cast_mul,Int.cast_add,Int.cast_ofNat,
    show (2 : Vertex).val = 2 from rfl,show (3 : Vertex).val = 3 from rfl,show (4 : Vertex).val = 4 from rfl]
  ring

end

/-! ## Arbitrary integer directions -/

section
variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)

namespace Lift

lemma expand (w : Array ℤ) :
    (m.allowed.toList.map fun c => L.pre.h c * (tally w c : ℝ)).sum =
    ((List.range 10).map fun j => (1 - edgeInner X j) * (w[j]! : ℝ)).sum := by
  let f := fun c j => if hasEdge c j then (w[j]! : ℝ) else 0
  have aux (l : List ℕ) (hl : ∀ j ∈ l, j < 10) :
      (m.allowed.toList.map fun c => L.pre.h c * (l.map (f c)).sum).sum =
      (l.map fun j => (1 - edgeInner X j) * (w[j]! : ℝ)).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := hl a List.mem_cons_self
      have eq : (m.allowed.toList.map fun c => L.pre.h c * f c a).sum =
          (1 - edgeInner X a) * (w[a]! : ℝ) := by
        rw [← L.gram_edge ha,← L.sum_h,← select_sum,← List.sum_map_mul_right]
        congr 1
        apply List.map_congr_left
        intro c _
        unfold f
        split <;> simp
      simp only [List.map_cons,List.sum_cons,mul_add,List.sum_map_add,eq,
        ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))]
  simp only [tally_cast]
  exact aux _ fun _ hj => List.mem_range.mp hj

/-- A stronger statement than required: every integer direction is valid. -/
lemma direction (hx : OnSphere X) (δ : ℝ) (z : List ℤ) (hz : z.length = 5)
    {e : ℕ} (he : e < 10) (d : Mask) :
    0 ≤ rowValue (quadRow m.allowed z e d) (L.point δ) := by
  let w := weights z
  have q := mul_nonneg (nonneg_form hx z hz)
    (mul_nonneg (L.p_pos he).le (L.pre.forceSupport d).1)
  rw [← L.expand] at q
  rw [quadRow,gather _ _ _ (fun _ => true) (fun c => L.pre.h c * (tally w c : ℝ))
    (-(L.P e * L.pre.v d)) ?_,L.eval_put _ _ _ he,val_empty]
  · simp only [List.filter_true,coord,L.pre.distanceEmpty,Int.cast_mul,zero_add,one_mul]
    unfold w
    convert q using 1
    ring
  · intro r c _
    by_cases hc : c = 0
    · subst c
      have h0 : (tally w 0 : ℝ) = 0 := by simp [tally_cast,hasEdge]
      simp [h0]
    · rw [ite_eq_left (bne_iff_ne.mpr hc),L.eval_put _ _ _ he,coord,Int.cast_neg]
      simp only [↓reduceIte,w]
      ring

lemma quadRows_ok (hx : OnSphere X) (δ : ℝ) (a : ℕ) {rs : Array Row}
    (h : L.inequalities δ rs) : L.inequalities δ (quadRows m.allowed a rs) := by
  unfold quadRows
  split
  · refine preserve _ _ _ ?_ h
    intro rows hr z hz
    split
    · refine preserve _ _ _ ?_ hr
      intro rows hr e he
      refine preserveA _ _ _ ?_ hr
      intro rows hr d _
      apply added hr
      rw [Sparse.normalize]
      exact L.direction hx δ z (size_vector hz) (List.mem_range.mp he) d
    · exact hr
  · exact h

end Lift

end

end
end FivePointMonotone.Solutions.Orders.Triple
