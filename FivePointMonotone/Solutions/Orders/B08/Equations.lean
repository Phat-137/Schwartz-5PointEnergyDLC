import FivePointMonotone.Solutions.Orders.B08.Secants
import FivePointMonotone.Solutions.Geometry.G11

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank

/-! ## The Gram kernel -/

section
/-- The nonconstant part of a Gram entry, times the other two factors. -/
def correction (ms : Array Mask) (r : Row) (a e : Edge) (d : Mask) (w : ℤ) :=
  ms.foldl (fun r c => if hasEdge c a then put ms r c e d w else r) r

def kernelTerm (ms : Array Mask) (i j : ℕ) (d : Mask) (r : Row) (k : ℕ) :=
  if k != j then
    let e := edge k j
    let w := sign k j
    let t := put ms r 0 e d w
    if i != k then correction ms t (edge i k) e d (-w) else t
  else r

def kernelRows (ms : Array Mask) : Array Row :=
  vertices.foldl (fun rs i => vertices.foldl (fun rs j => (proper ms).foldl
    (fun rs d => addRow rs (normalized (vertices.foldl (kernelTerm ms i j d) #[]))) rs) rs) #[]

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)
namespace Lift

lemma eval_corr (δ : ℝ) (r : Row) (i k : Vertex) (h : i ≠ k)
    {e : ℕ} (he : e < 10) (d : Mask) (w : ℤ) :
    rowValue (correction m.allowed r (edge i k) e d w) (L.point δ) =
      rowValue r (L.point δ) + (1 - ip X i k) * (w * L.P e * L.pre.v d) := by
  rw [← L.gram i k h]
  apply gather
  intro s c _
  split
  · rw [L.eval_put _ _ _ he,coord]
    ring
  · simp

lemma eval_kernelTerm (δ : ℝ) (r : Row) (i j k : Vertex) (d : Mask) :
    rowValue (kernelTerm m.allowed i j d r k) (L.point δ) = rowValue r (L.point δ) +
      ip X i k * plucker L.gale.data k j * L.pre.v d := by
  by_cases hkj : k = j
  · subst k
    simp [kernelTerm,plucker,mul_comm]
  have he := edge_ok _ _ hkj
  rw [kernelTerm,ite_eq_left (bne_iff_ne.mpr (mt Fin.ext hkj))]
  dsimp only
  rw [← L.signed _ _ hkj]
  by_cases hik : i = k
  · subst i
    have h1 : ip X k k = 1 := by simpa [L.pre.distanceEmpty] using L.pre.gram k k
    simp [L.eval_put _ _ _ he,coord,L.pre.distanceEmpty,h1,mul_assoc]
  · rw [ite_eq_left (bne_iff_ne.mpr (mt Fin.ext hik)),L.eval_corr _ _ _ _ hik he,
      L.eval_put _ _ _ he,coord,L.pre.distanceEmpty,Int.cast_neg]
    ring

lemma kernel (δ : ℝ) : validRows (fun r => rowValue r (L.point δ) = 0) (kernelRows m.allowed) := by
  unfold kernelRows
  refine preserve _ _ _ ?_ (by simp [validRows])
  intro rs h i hi
  obtain ⟨i,rfl⟩ := as_vertex hi
  refine preserve _ _ _ ?_ h
  intro rs h j hj
  obtain ⟨j,rfl⟩ := as_vertex hj
  refine preserveA _ _ _ ?_ h
  intro rs h d _
  apply added h
  rw [Sparse.normalize,scan_vertices _ _ (fun k => ip X i k * plucker L.gale.data k j * L.pre.v d)
    (fun r k => L.eval_kernelTerm δ r i j k d),← Finset.sum_mul,L.gale.gramKernel]
  simp

end Lift

end

/-! ## Stress columns, including diagonal entries -/

section
def diagonal (ms : Array Mask) (s : ℕ) (e : Edge) (w : ℤ) (r : Row) (k : ℕ) :=
  if k != s then
    let a := edge k s
    (proper ms).foldl (fun r d => if !hasEdge d a then
      correction ms (put ms r 0 e d (-w)) a e d w else r) r
  else r

def colTerm (ms : Array Mask) (s : ℕ) (c : Mask) (r : Row) (v : ℕ × Edge × ℤ) :=
  let (t,e,w) := v
  if t != s then
    (proper ms).foldl (fun r d => if !hasEdge d (edge t s) then put ms r c e d w else r) r
  else vertices.foldl (diagonal ms s e w) r

def colMasks (ms : Array Mask) (i j k s : ℕ) :=
  if s == i || s == j || s == k then #[0] else ms

def columns (ms : Array Mask) (init : Array Row) :=
  triples.foldl (fun rs (i,j,k) => vertices.foldl (fun rs s =>
    (colMasks ms i j k s).foldl (fun rs c =>
      addRow rs (normalized ((variants i j k).foldl (colTerm ms s c) #[]))) rs) rs) init

lemma as_triple {a b c : ℕ} (h : (a,b,c) ∈ triples) :
    ∃ i j k : Vertex, i.val = a ∧ j.val = b ∧ k.val = c ∧ i < j ∧ j < k := by
  simp [triples,edges,vertices] at h
  exact ⟨⟨a,by omega⟩,⟨b,by omega⟩,⟨c,by omega⟩,rfl,rfl,rfl,by simp; omega,by simp; omega⟩

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)
namespace Lift

local notation "A" => scale (f := f) (X := X)

lemma diagTerm (δ : ℝ) (r : Row) (s k : Vertex) {e : ℕ} (he : e < 10) (w : ℤ) :
    rowValue (diagonal m.allowed s e w r k) (L.point δ) = rowValue r (L.point δ) +
      (if k ≠ s then ip X s k * force f X s k else 0) * (-w * L.P e / A) := by
  by_cases h : k = s
  · subst k; simp [diagonal]
  rw [diagonal,ite_eq_left (bne_iff_ne.mpr (mt Fin.ext h)),ite_eq_left h]
  dsimp only
  rw [gather _ _ _ (fun d => !hasEdge d (edge k s)) L.pre.v (-ip X k s * w * L.P e) ?_,
    L.forces k s h]
  · unfold force
    rw [Neighbors.sym X k s]
    ring
  · intro a d _
    split
    · rw [L.eval_corr _ _ _ _ h he,L.eval_put _ _ _ he,coord,L.pre.distanceEmpty,Int.cast_neg]
      ring
    · simp

lemma variant (δ : ℝ) (r : Row) (s t : Vertex) (c : Mask) (hc : t = s → c = 0)
    {e : ℕ} (he : e < 10) (w : ℤ) :
    rowValue (colTerm m.allowed s c r (t,e,w)) (L.point δ) = rowValue r (L.point δ) +
      L.pre.h c * (w * L.P e * stress f X t s) / A := by
  by_cases h : t = s
  · rw [hc h,L.pre.distanceEmpty]
    subst t
    simp only [colTerm,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,stress,↓reduceIte]
    rw [scan_vertices _ _ _ (fun b k => L.diagTerm δ b s k he w),
      ← Finset.sum_mul,← Finset.sum_filter,Finset.filter_ne']
    ring
  · simp only [colTerm,show (t.val != s.val) = true from bne_iff_ne.mpr (mt Fin.ext h),
      ↓reduceIte,stress,ite_eq_right h]
    rw [gather _ _ _ (fun d => !hasEdge d (edge t s)) L.pre.v (L.pre.h c * w * L.P e) ?_,
      L.forces t s h]
    · ring
    · intro b d _
      split
      · rw [L.eval_put _ _ _ he,coord]
        ring
      · simp

lemma columns_ok (δ : ℝ) {rs : Array Row} (h : validRows (fun r => rowValue r (L.point δ) = 0) rs) :
    validRows (fun r => rowValue r (L.point δ) = 0) (columns m.allowed rs) := by
  refine preserve _ _ _ ?_ h
  rintro rows hr ⟨a,b,c⟩ ht
  obtain ⟨i,j,k,rfl,rfl,rfl,hij,hjk⟩ := as_triple ht
  have hik := hij.trans hjk
  refine preserve _ _ _ ?_ hr
  intro rows hr s hs
  obtain ⟨s,rfl⟩ := as_vertex hs
  refine preserveA _ _ _ ?_ hr
  intro rows hr c hc
  have hi (h : i = s) : c = 0 := by subst i; simpa [colMasks] using hc
  have hj (h : j = s) : c = 0 := by subst j; simpa [colMasks] using hc
  have hk (h : k = s) : c = 0 := by subst k; simpa [colMasks] using hc
  apply added hr
  rw [Sparse.normalize]
  simp only [variants,List.foldl_cons,List.foldl_nil]
  rw [L.variant _ _ _ _ _ hk (edge_ok i j hij.ne),L.variant _ _ _ _ _ hj (edge_ok i k hik.ne),
    L.variant _ _ _ _ _ hi (edge_ok j k hjk.ne),L.p_ordered _ _ hij,L.p_ordered _ _ hik,
    L.p_ordered _ _ hjk,val_empty]
  norm_num
  have eq := g11.columns f X L.gale i j k s hij hjk
  linear_combination (L.pre.h c / A) * eq

end Lift

end

/-! ## Complementary triangles -/

section
open scoped Matrix

def face (e : ℕ) :=
  let (a,b) := edges[e]!
  edges.filter fun (i,j) => i != a && i != b && j != a && j != b

def labels (q : RankOrder) (e : ℕ) := (face e).map fun (i,j) => q[edge i j]!

def complement (q : RankOrder) (e : ℕ) := (labels q e).mergeSort

lemma face_spec {e : ℕ} (he : e < 10) : ∃ i j k : Vertex, i < j ∧ j < k ∧
    face e = [(i.val,j.val),(i.val,k.val),(j.val,k.val)] ∧
    (remaining i j k).getD 0 0 = first e ∧ (remaining i j k).getD 1 0 = second e :=
  (by decide : ∀ a : Fin 10, ∃ i j k : Vertex, i < j ∧ j < k ∧
    face a = [(i.val,j.val),(i.val,k.val),(j.val,k.val)] ∧
    (remaining i j k).getD 0 0 = first a ∧ (remaining i j k).getD 1 0 = second a) ⟨e,he⟩

/-- The three edge labels suffice. Neither an orientation nor a matching of
the vertices of the two triangles has to be chosen. -/
def gram3 (l : List ℝ) := 1 + 2*l.prod - (l.map (· ^ 2)).sum

lemma det_sq {X : Config} (hx : OnSphere X) (i j k : Vertex) :
    (tripleDet X i j k)^2 = gram3 [ip X i j,ip X i k,ip X j k] := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun p q => (![X i,X j,X k] q) p
  have he (a b : Fin 3) : (Uᵀ * U) a b = dot (![X i,X j,X k] a) (![X i,X j,X k] b) := by
    rw [Matrix.mul_apply]
    rfl
  change U.det ^ 2 = _
  rw [pow_two,← show (Uᵀ * U).det = U.det * U.det
    by rw [Matrix.det_mul,Matrix.det_transpose],Matrix.det_fin_three]
  simp only [he,Matrix.cons_val_zero,Matrix.cons_val_one,show (![X i,X j,X k] (2 : Fin 3)) = X k by rfl,hx i,hx j,hx k]
  have sym (x y : Point) : dot y x = dot x y := dotProduct_comm _ _
  simp only [gram3,ip,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,List.sum_cons,
    List.sum_nil,sym (X i) (X j),sym (X i) (X k),sym (X j) (X k)]
  ring

def faceRows (ms : Array Mask) (q : RankOrder) (init : Array Row) :=
  (List.range 10).foldl (fun rs e => (later e 10).foldl (fun rs a =>
    if complement q e == complement q a then
      ms.foldl (fun rs c => (proper ms).foldl (fun rs d =>
        addRow rs (put ms (put ms #[] c e d 1) c a d (-1))) rs) rs
    else rs) rs) init

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)

namespace Lift
include L in
lemma read_labels : ∃ u : ℕ → ℝ, ∀ i j : Vertex, i ≠ j → u (rank q i j) = ip X i j := by
  let S := {p : Vertex × Vertex // p.1 ≠ p.2}
  let r := fun p : S => rank q p.val.1 p.val.2
  let t := fun p : S => ip X p.val.1 p.val.2
  have h : Function.FactorsThrough t r :=
    fun a b eq => ((ranks L.realises) _ _ _ _ a.property b.property).2.mp eq
  exact ⟨Function.extend r t 0,fun i j hij => h.extend_apply 0 ⟨(i,j),hij⟩⟩

lemma equal_face (hx : OnSphere X) {e a : ℕ} (he : e < 10) (ha : a < 10)
    (h : complement q e = complement q a) : L.P e = L.P a := by
  obtain ⟨u,hu⟩ := L.read_labels
  obtain ⟨s,hs,hd⟩ := L.gale.complementary
  have eq (b : ℕ) (hb : b < 10) : gram3 ((labels q b).map u) = s^2 * (L.P b)^2 := by
    obtain ⟨i,j,k,hij,hjk,hspec,h₁,h₂⟩ := face_spec hb
    rw [labels,hspec]
    change gram3 [u (rank q i j),u (rank q i k),u (rank q j k)] = _
    rw [hu _ _ hij.ne,hu _ _ (hij.trans hjk).ne,hu _ _ hjk.ne,← det_sq hx,
      hd _ _ _ hij hjk,h₁,h₂,mul_pow,mul_pow,← pow_mul,Nat.mul_comm _ 2,pow_mul,neg_one_sq,
      one_pow,mul_one,P]
  have perm : (labels q e).Perm (labels q a) := by
    apply (List.mergeSort_perm _ _).symm.trans
    change (complement q e).Perm _
    rw [h]
    exact List.mergeSort_perm _ _
  have val : gram3 ((labels q e).map u) = gram3 ((labels q a).map u) := by
    rw [gram3,gram3,(perm.map u).prod_eq,((perm.map u).map (· ^ 2)).sum_eq]
  rw [eq _ he,eq _ ha] at val
  exact (sq_eq_sq₀ (L.p_pos he).le (L.p_pos ha).le).mp (mul_left_cancel₀ (pow_ne_zero 2 hs) val)

lemma faces_ok (hx : OnSphere X) (δ : ℝ) {rs : Array Row}
    (h : validRows (fun r => rowValue r (L.point δ) = 0) rs) :
    validRows (fun r => rowValue r (L.point δ) = 0) (faceRows m.allowed q rs) := by
  refine preserve _ _ _ ?_ h
  intro rows hr e he
  have he' := List.mem_range.mp he
  refine preserve _ _ _ ?_ hr
  intro rows hr a ha
  have ha' := (later_iff.mp ha).2
  split
  · rename_i eq
    have same := L.equal_face hx he' ha' (beq_iff_eq.mp eq)
    refine preserveA _ _ _ ?_ hr
    intro rows hr c _
    refine preserveA _ _ _ ?_ hr
    intro rows hr d _
    apply added hr
    rw [L.eval_put _ _ _ ha',L.eval_put _ _ _ he']
    simp [coord,same]
  · exact hr

end Lift

end

/-! ## Equal neighbors -/

section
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

end
end FivePointMonotone.Solutions.Orders.Triple
