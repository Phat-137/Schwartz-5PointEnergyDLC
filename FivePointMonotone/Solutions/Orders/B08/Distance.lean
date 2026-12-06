import FivePointMonotone.Solutions.Orders.B08.Equations

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank

/-! ## Encoding and lifting a distance row -/

section
abbrev Term := Mask × Edge × ℤ

def encode (ms : Array Mask) (r : DistanceRow) : Row :=
  r.map fun (c,e,w) => ((maskIndex ms).getD c 0 * 10 + e,w)

def decode (ms : Array Mask) (r : Row) : DistanceRow :=
  r.map fun (k,w) => (ms[k/10]!,k%10,w)

def choices (ms : Array Mask) (r : DistanceRow) :=
  if r.any (fun (h,_,_) => h != 0) then #[0] else ms

def combine (ms : Array Mask) (c d : Mask) (r : DistanceRow) : Row :=
  r.foldl (fun row (h,e,w) => put ms row (if h == 0 then c else h) e d w) #[]

def distances (ms : Array Mask) : Array Row :=
  (distanceRows ms 1 5).foldl (fun rs raw =>
    let r := decode ms (normalized (encode ms raw))
    (choices ms r).foldl (fun rs c => (proper ms).foldl (fun rs d =>
      addRow rs (normalized (combine ms c d r))) rs) rs) #[]

def Legal (ms : Array Mask) (t : Term) := t.1 ∈ ms ∧ t.2.1 < 10

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)
namespace Lift

def price (t : Term) := (t.2.2 : ℝ) * (L.pre.h t.1 * L.P t.2.1)

def cost (l : List Term) := (l.map L.price).sum

def Good (r : DistanceRow) : Prop :=
  (∀ t ∈ r.toList, Legal m.allowed t) ∧ 0 ≤ L.cost r.toList

def twoPoint (j : ℕ) := L.pre.h m.allowed[j/10]! * L.P (j%10)

lemma transfer (r : DistanceRow) (hr : ∀ t ∈ r.toList, Legal m.allowed t) :
    L.cost (decode m.allowed (normalized (encode m.allowed r))).toList = L.cost r.toList := by
  have decoded (b : Row) : L.cost (decode m.allowed b).toList = rowValue b L.twoPoint := by
    simp [cost,decode,rowValue,List.map_map,Function.comp_def,price,twoPoint]
  rw [decoded,Sparse.normalize]
  simp only [rowValue,cost,encode,Array.toList_map,List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨c,e,w⟩ ht
  obtain ⟨hc,he⟩ := hr _ ht
  change c ∈ m.allowed at hc
  change e < (10 : ℕ) at he
  have h : m.allowed[(maskIndex m.allowed).getD c 0]! = c := (locate hc).2
  let i := (maskIndex m.allowed).getD c 0
  have eq (k b : ℕ) (hb : b < 10) : (k*10+b)/10 = k ∧ (k*10+b)%10 = b := by omega
  simp only [Function.comp_apply,price,twoPoint,(eq i e he).1,(eq i e he).2,h,i]

lemma combine_cost (δ : ℝ) (r : DistanceRow) (c d : Mask)
    (hc : c ∈ choices m.allowed r) (he : ∀ t ∈ r.toList, t.2.1 < 10) :
    rowValue (combine m.allowed c d r) (L.point δ) =
      L.cost r.toList * (L.pre.h c * L.pre.v d) := by
  rw [combine,← Array.foldl_toList,total _ _ _ (fun t => L.price t * (L.pre.h c * L.pre.v d)) ?_,
    val_empty,zero_add,List.sum_map_mul_right]
  · rfl
  rintro b ⟨h,e,w⟩ ht
  rw [L.eval_put _ _ _ (show e < 10 from he _ ht)]
  by_cases h0 : h = 0
  · subst h
    simp only [beq_self_eq_true,↓reduceIte,price,coord,L.pre.distanceEmpty]
    ring
  · have ha : r.any (fun (a,_,_) => a != 0) = true :=
      Array.any_eq_true'.mpr ⟨(h,e,w),by simpa using ht,bne_iff_ne.mpr h0⟩
    have hz : c = 0 := by simpa [choices,ha] using hc
    simp only [hz,beq_eq_false_iff_ne.mpr h0,Bool.false_eq_true,↓reduceIte,price,coord,
      L.pre.distanceEmpty]
    ring

lemma distances_ok (δ : ℝ) (good : ∀ r ∈ distanceRows m.allowed 1 5, L.Good r) :
    L.inequalities δ (distances m.allowed) := by
  refine preserveA _ _ _ ?_ (by simp [inequalities,validRows])
  intro rows hr raw hraw
  dsimp only
  refine preserveA _ _ _ ?_ hr
  intro rows hr c hc
  refine preserveA _ _ _ ?_ hr
  intro rows hr d _
  apply added hr
  rw [Sparse.normalize,L.combine_cost _ _ _ _ hc ?_,L.transfer _ (good _ hraw).1]
  · exact mul_nonneg (good _ hraw).2
      (mul_nonneg (L.pre.distanceSupport c).1 (L.pre.forceSupport d).1)
  · simp only [decode,Array.toList_map,List.mem_map]
    rintro _ ⟨⟨k,w⟩,_,rfl⟩
    exact Nat.mod_lt _ (by decide)

end Lift

end

/-! ## Signs in the plane inequalities -/

section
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

/-! ## All rows returned by distanceRows -/

section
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

end
end FivePointMonotone.Solutions.Orders.Triple
