import FivePointMonotone.Solutions.Orders.B02.Sparse
import FivePointMonotone.Solutions.Orders.B02.Hints
import FivePointMonotone.Solutions.Orders.B08.Program

namespace FivePointMonotone.Solutions.Orders.Batches.Pivots
open Triple
open FivePointMonotone.OrderCertificate

/-! Each Gram row and each stress column has a pivot which survives
normalization. In particular the row numbers in a certificate can be
computed without constructing the preceding rows. -/

variable {ms : Array Mask} {a b E : ℕ}

def position (ms : Array Mask) (a b E : ℕ) :=
  10 * (table (nested ms)).getD (a,b) 0 + E

def read (ms : Array Mask) (a b E : ℕ) (r : Row) : ℤ :=
  Batches.Sparse.coeff r.toList (position ms a b E)

lemma read_put (hab : (a,b) ∈ nested ms) (hE : E < 10)
    (r : Row) (c d e : ℕ) (he : e < 10) (w : ℤ) :
    read ms a b E (put ms r c e d w) = read ms a b E r +
      if c = a ∧ d = b ∧ e = E then w else 0 := by
  have h := lookup (nested ms) (c,d)
  rw [put,Std.HashMap.get?_eq_getElem?]
  cases hi : (table (nested ms))[(c,d)]? with
  | none =>
    simp only [hi] at h
    have hn : ¬(c = a ∧ d = b ∧ e = E) := by
      rintro ⟨rfl,rfl,_⟩; exact h hab
    simp [hn]
  | some i =>
    simp only [hi] at h
    have eq : 10*i+e = position ms a b E ↔ c = a ∧ d = b ∧ e = E := by
      unfold position
      refine ⟨fun hx => ?_,?_⟩
      · have ix : i = (table (nested ms)).getD (a,b) 0 := by omega
        have hh := (locate hab).2
        rw [← ix,h.2] at hh
        exact ⟨(Prod.mk.inj hh).1,(Prod.mk.inj hh).2,by omega⟩
      · rintro ⟨rfl,rfl,rfl⟩
        simp [Std.HashMap.getD_eq_getD_getElem?,hi]
    simp [read,Batches.Sparse.coeff,eq]

lemma survives {r : Row} (h : read ms a b E r ≠ 0) :
    (normalized r).isEmpty = false := by
  have hv := (Batches.Sparse.mem r (position ms a b E) _).mpr ⟨rfl,h⟩
  cases e : (normalized r).isEmpty with
  | false => rfl
  | true => simp [Array.isEmpty_iff.mp e] at hv

private lemma fixed {α : Type} (f : Row → α → Row) (g : Row → ℤ)
    (xs : Array α) (h : ∀ r x, g (f r x) = g r) (r : Row) :
    g (xs.foldl f r) = g r := by
  apply preserveA (fun t => g t = g r) _ f _ rfl
  exact fun t ht x _ => (h t x).trans ht

lemma read_corr (hab : (a,b) ∈ nested ms) (hE : E < 10)
    (r : Row) (f e d : ℕ) (he : e < 10) (w : ℤ) (h : a = 0 ∨ e ≠ E) :
    read ms a b E (correction ms r f e d w) = read ms a b E r := by
  apply fixed
  intro t c
  split
  · rename_i hc
    rw [read_put hab hE _ _ _ _ he]
    have ne : ¬ (c = a ∧ d = b ∧ e = E) := by
      rintro ⟨rfl,_,rfl⟩
      have hz : c = 0 := h.resolve_right (by simp)
      simp [hz,hasEdge] at hc
    simp [ne]
  · rfl

/-- For the column at vertex j, use the edge to vertex zero, or to
vertex one if j itself is zero. -/
def anchor (j : ℕ) := edge (if j = 0 then 1 else 0) j

def gramWeight (j k : ℕ) : ℤ :=
  if k ≠ j ∧ edge k j = anchor j then sign k j else 0

lemma gram {j : ℕ} (i : ℕ) (hj : j ∈ vertices) (hz : 0 ∈ ms)
    {d : ℕ} (hd : d ∈ proper ms) :
    (normalized (vertices.foldl (kernelTerm ms i j d) #[])).isEmpty = false := by
  have hab : (0,d) ∈ nested ms := mem_nested.mpr ⟨hz,hd,by simp [subset]⟩
  have hE : anchor j < 10 := (by decide : ∀ j ∈ vertices, anchor j < 10) j hj
  have step (r : Row) (k : ℕ) (hk : k ∈ vertices) :
      read ms 0 d (anchor j) (kernelTerm ms i j d r k) =
        read ms 0 d (anchor j) r + gramWeight j k := by
    by_cases h : k = j
    · simp [kernelTerm,gramWeight,h]
    have he : edge k j < 10 :=
      (by decide : ∀ j ∈ vertices, ∀ k ∈ vertices, k ≠ j → edge k j < 10) j hj k hk h
    simp only [kernelTerm,bne_iff_ne.mpr h,↓reduceIte]
    split
    · rw [read_corr hab hE _ _ _ _ he _ (.inl rfl),read_put hab hE _ _ _ _ he]
      simp [gramWeight,h]
    · rw [read_put hab hE _ _ _ _ he]
      simp [gramWeight,h]
  have run (l : List ℕ) (hl : ∀ k ∈ l, k ∈ vertices) (r : Row) :
      read ms 0 d (anchor j) (l.foldl (kernelTerm ms i j d) r) =
        read ms 0 d (anchor j) r + (l.map (gramWeight j)).sum := by
    induction l generalizing r with
    | nil => simp
    | cons k l ih =>
      rw [List.foldl_cons,ih (fun t ht => hl t (List.mem_cons_of_mem k ht)),
        step r k (hl k List.mem_cons_self),List.map_cons,List.sum_cons,add_assoc]
  apply survives (ms := ms) (a := 0) (b := d) (E := anchor j)
  rw [run vertices (fun _ h => h),show read ms 0 d (anchor j) #[] = 0 by rfl,zero_add]
  exact (by decide +kernel : ∀ j ∈ vertices, (vertices.map (gramWeight j)).sum ≠ 0) j hj


lemma column_skip (hab : (a,b) ∈ nested ms) (hE : E < 10)
    (s c t e : ℕ) (w : ℤ) (he : e < 10) (hne : e ≠ E) (r : Row) :
    read ms a b E (colTerm ms s c r (t,e,w)) = read ms a b E r := by
  simp only [colTerm]
  split
  · apply fixed
    intro r d
    split
    · rw [read_put hab hE _ _ _ _ he]
      simp [hne]
    · rfl
  · apply preserve (fun z => read ms a b E z = read ms a b E r) _ _ _ rfl
    intro z hz k _
    refine Eq.trans ?_ hz
    unfold diagonal
    split
    · apply fixed
      intro u d
      split
      · rw [read_corr hab hE _ _ _ _ he _ (.inr hne),read_put hab hE _ _ _ _ he]
        simp [hne]
      · rfl
    · rfl

lemma column_hit (hab : (a,0) ∈ nested ms) (hE : E < 10)
    (s t : ℕ) (ht : t ≠ s) (r : Row) :
    read ms a 0 E (colTerm ms s a r (t,E,1)) = read ms a 0 E r +
      ((proper ms).toList.count 0 : ℤ) := by
  simp only [colTerm,bne_iff_ne.mpr ht,↓reduceIte,← Array.foldl_toList]
  generalize (proper ms).toList = ds
  induction ds generalizing r with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons,ih]
    by_cases hd : d = 0
    · subst d
      rw [ite_eq_left (show (!hasEdge 0 (edge t s)) = true from by simp [hasEdge]),
        read_put hab hE _ _ _ _ hE]
      simp
      omega
    · rw [List.count_cons_of_ne hd]
      split
      · rw [read_put hab hE _ _ _ _ hE]
        simp [hd]
      · rfl

/-- Among the two variants of weight +1, at least one is off the
diagonal. Its coordinate with second mask zero cannot be cancelled. -/
lemma column {i j k : ℕ} (h : (i,j,k) ∈ triples) (s : ℕ) (hz : 0 ∈ ms)
    {c : ℕ} (hc : c ∈ colMasks ms i j k s) :
    (normalized ((variants i j k).foldl (colTerm ms s c) #[])).isEmpty = false := by
  have hc' : c ∈ ms := by
    unfold colMasks at hc
    split at hc
    · simp only [Array.mem_singleton] at hc
      exact hc.symm ▸ hz
    · exact hc
  have h0 : 0 ∈ proper ms := Array.mem_filter.mpr ⟨hz,by decide⟩
  have hab : (c,0) ∈ nested ms := mem_nested.mpr ⟨hc',h0,by simp [subset]⟩
  have hn : (((proper ms).toList.count 0) : ℤ) ≠ 0 := by
    have hp := List.count_pos_iff.mpr (show 0 ∈ (proper ms).toList by simpa)
    omega
  obtain ⟨hik,ha,hb,hd,ba,da,bd⟩ :=
    (by decide +kernel : ∀ v ∈ triples,
      v.1 ≠ v.2.2 ∧ edge v.2.1 v.2.2 < 10 ∧ edge v.1 v.2.2 < 10 ∧ edge v.1 v.2.1 < 10 ∧
      edge v.1 v.2.2 ≠ edge v.2.1 v.2.2 ∧ edge v.1 v.2.1 ≠ edge v.2.1 v.2.2 ∧
      edge v.1 v.2.2 ≠ edge v.1 v.2.1) (i,j,k) h
  by_cases hi : i = s
  · apply survives (ms := ms) (a := c) (b := 0) (E := edge i j)
    have hk : k ≠ s := fun e => hik (hi.trans e.symm)
    simp only [variants,List.foldl_cons,List.foldl_nil]
    rw [column_hit hab hd _ _ hk,column_skip hab hd _ _ _ _ _ hb bd,
      column_skip hab hd _ _ _ _ _ ha (Ne.symm da)]
    simp only [read,Batches.Sparse.coeff,List.map_nil,List.sum_nil,zero_add]
    exact hn
  · apply survives (ms := ms) (a := c) (b := 0) (E := edge j k)
    simp only [variants,List.foldl_cons,List.foldl_nil]
    rw [column_skip hab ha _ _ _ _ _ hd da,column_skip hab ha _ _ _ _ _ hb ba,
      column_hit hab ha _ _ hi]
    simp only [read,Batches.Sparse.coeff,List.map_nil,List.sum_nil,zero_add]
    exact hn


/-- Raw equations in the exact order of the certificate. -/
def gramRows (ms : Array Mask) : List Row :=
  vertices.flatMap fun i => vertices.flatMap fun j =>
    (proper ms).toList.map fun d => vertices.foldl (kernelTerm ms i j d) #[]

def stressRows (ms : Array Mask) : List Row :=
  triples.flatMap fun (i,j,k) => vertices.flatMap fun s =>
    (colMasks ms i j k s).toList.map fun c =>
      (variants i j k).foldl (colTerm ms s c) #[]

def rows (ms : Array Mask) := gramRows ms ++ stressRows ms

lemma nonempty (hz : 0 ∈ ms) :
    ∀ r ∈ rows ms, (normalized r).isEmpty = false := by
  intro r hr
  rcases List.mem_append.mp hr with hg|hs
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hg
    obtain ⟨j,hj,hj'⟩ := List.mem_flatMap.mp hi
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hj'
    exact gram i hj hz (by simpa using hd)
  · obtain ⟨⟨i,j,k⟩,ht,ht'⟩ := List.mem_flatMap.mp hs
    obtain ⟨s,_,hs'⟩ := List.mem_flatMap.mp ht'
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hs'
    exact column ht s hz (by simpa using hc)

private lemma all_rows (l : List Row) (h : ∀ r ∈ l, (normalized r).isEmpty = false)
    (init : Array Row) :
    l.foldl (fun rs r => addRow rs (normalized r)) init = init ++ (l.map normalized).toArray := by
  induction l generalizing init with
  | nil => simp
  | cons r l ih =>
    rw [List.foldl_cons,ih (fun t ht => h t (List.mem_cons_of_mem r ht))]
    rw [addRow,h r List.mem_cons_self]
    apply Array.toList_inj.mp
    simp

/-- No conditional insertions remain. Dropping empty rows in the original
checker has no effect on the numbering of either block. -/
theorem numbering (hz : 0 ∈ ms) :
    columns ms (kernelRows ms) = ((rows ms).map normalized).toArray := by
  have h := all_rows _ (nonempty hz) #[]
  rw [Array.empty_append] at h
  rw [← h]
  simp only [rows,gramRows,stressRows,List.foldl_append,List.foldl_flatMap,List.foldl_map,
    Array.foldl_toList,columns,kernelRows]

end FivePointMonotone.Solutions.Orders.Batches.Pivots

namespace FivePointMonotone.Solutions.Orders.Batches

namespace Sorted

open Batches.Sparse Batches.Sparse.Tree

/-- A single forward pass when the multiplier indices are increasing.
Skip unselected rows without expanding their coefficients. -/
def walk (d w n : ℕ) : List Entry → ℕ → List Row → Tree → Option Tree
  | [], _, _, t => some t
  | (i,v)::l, base, rows, t =>
    if i < base || v == 0 then none else
    match rows.drop (i-base) with
    | [] => none
    | r::rs =>
      if r.toList.all (fun e => decide (e.1 < w)) then
        if i < n then walk d w n l (i+1) rs (r.toList.foldl (push d v) t)
        else if v > 0 then walk d w n l (i+1) rs (r.toList.foldl (push d (-v)) t)
        else none
      else none

lemma follow (d w : ℕ) (a b : Array Row) (l : List Entry) (base : ℕ)
    (t out : Tree) (s : Array Bool) (hs : s.size = a.size+b.size)
    (fresh : ∀ i ≥ base, i < s.size → s[i]! = false)
    (h : walk d w a.size l base ((a ++ b).toList.drop base) t = some out) :
    Batches.Sparse.Tree.scan d w a b l t s = some out := by
  induction l generalizing t s base with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨i,v⟩ := x
    rw [walk] at h
    split at h
    · contradiction
    rename_i ok
    simp only [Bool.not_eq_true,Bool.or_eq_false_iff,decide_eq_false_iff_not] at ok
    have ib : base ≤ i := Nat.le_of_not_lt ok.1
    rw [List.drop_drop,Nat.add_sub_of_le ib] at h
    by_cases hi : i < (a ++ b).toList.length
    · have is : i < s.size := by simpa [hs] using hi
      rw [List.drop_eq_getElem_cons hi] at h
      have step (u : Tree) (e : walk d w a.size l (i+1)
          ((a ++ b).toList.drop (i+1)) u = some out) :
          Batches.Sparse.Tree.scan d w a b l u (s.set! i true) = some out := by
        apply ih (i+1) u _ (by simpa) _ e
        intro j hj bj
        rw [Array.getElem!_set!_ne _ _ _ _ (show i ≠ j by omega)]
        exact fresh _ (by omega) (by simpa using bj)
      rw [Batches.Sparse.Tree.scan]
      simp only [decide_eq_false (Nat.not_le.mpr is),fresh i ib is,ok.2,
        Bool.false_or,Bool.false_eq_true,↓reduceIte]
      by_cases hx : i < a.size
      · have atrow : (a ++ b).toList[i] = a[i]! := by
          rw [Array.getElem_toList,Array.getElem_append_left hx,getElem!_pos a i hx]
        simp only [atrow,hx,↓reduceIte] at h ⊢
        split at h
        · rename_i good
          rw [ite_eq_left good]
          exact step _ h
        · contradiction
      · have iy : i - a.size < b.size := by omega
        have atrow : (a ++ b).toList[i] = b[i-a.size]! := by
          rw [Array.getElem_toList,Array.getElem_append_right (Nat.le_of_not_lt hx),
            getElem!_pos b (i-a.size) iy]
        simp only [atrow,hx,↓reduceIte] at h ⊢
        split at h
        · rename_i good
          split at h
          · rename_i pos
            rw [ite_eq_left pos,ite_eq_left good]
            exact step _ h
          · contradiction
        · contradiction
    · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hi)] at h
      contradiction

theorem checked {d w : ℕ} {a b : Array Row} {weights : Array Entry} {out : Tree}
    (bound : w ≤ 2^d)
    (h : walk d w a.size weights.toList 0 (a.toList ++ b.toList) .nil = some out) :
    replayResidual w a b weights = some (vector d w out) := by
  have e : replay d w a b weights = some out := by
    refine follow _ _ _ _ _ 0 _ _ _ (by simp) ?_ (by simpa using h)
    intro i _ hi
    rw [getElem!_pos (Array.replicate (a.size + b.size) false) i hi,Array.getElem_replicate]
  rw [Batches.Sparse.Tree.replay_eq bound,e,Option.map_some]

end Sorted
end FivePointMonotone.Solutions.Orders.Batches
namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open OrderCertificate Triple

abbrev Pairs := Array (Mask × Mask)
def index (ps : Pairs) (cd : Mask × Mask) : Option ℕ :=
  (ps.toList.foldl (fun (r,n) t => (if t == cd then some n else r,n+1)) (none,0)).1

def insert (atPair : Mask × Mask → Option ℕ) (r : Row) (c e d : ℕ) (w : ℤ) : Row :=
  match (atPair (c,d)).map (fun i => 10*i+e) with
  | some k => r.push (k,w)
  | none => r

abbrev Write := Row → Mask → Edge → Mask → ℤ → Row
def raw (ms : Array Mask) (go : Write) : List Row :=
  let corr := fun (r : Row) (a e d : ℕ) (w : ℤ) =>
    ms.foldl (fun r c => if hasEdge c a then go r c e d w else r) r
  let gr := fun (i j d : ℕ) (r : Row) (k : ℕ) =>
    if k != j then
      let e := edge k j
      let w := sign k j
      let t := go r 0 e d w
      if i != k then corr t (edge i k) e d (-w) else t
    else r
  let diag := fun (s e : ℕ) (w : ℤ) (r : Row) (k : ℕ) =>
    if k != s then
      let a := edge k s
      (proper ms).foldl (fun r d => if !hasEdge d a then
        corr (go r 0 e d (-w)) a e d w else r) r
    else r
  let col := fun (s c : ℕ) (r : Row) (v : ℕ × Edge × ℤ) =>
    let (t,e,w) := v
    if t != s then
      (proper ms).foldl (fun r d => if !hasEdge d (edge t s) then go r c e d w else r) r
    else vertices.foldl (diag s e w) r
  (vertices.flatMap fun i => vertices.flatMap fun j =>
    (proper ms).toList.map fun d => vertices.foldl (gr i j d) #[]) ++
  (triples.flatMap fun (i,j,k) => vertices.flatMap fun s =>
    (colMasks ms i j k s).toList.map fun c => (variants i j k).foldl (col s c) #[])

def front (ms : Array Mask) : Array Row :=
  (raw ms (insert (index (nested ms)))).toArray

open Batches.Sparse.Tree

def nn : Batches.Sparse.Tree → Bool
  | .nil => true
  | .node v l r => 0 ≤ v && nn l && nn r

def result (w : Witness) :=
  replay 12 (10 * (nested w.model.allowed).size) (front w.model.allowed) #[] w.multipliers

def score (w : Witness) (i : ℕ) : Bool :=
  let ps := nested w.model.allowed
  match result w with
  | none => false
  | some t => nn t && i < 10 * ps.size && 0 < get 12 t i &&
      w.claims.all (fun p => axisActive (oriented p) ⟨ps[i/10]!.1,some ps[i/10]!.2⟩)

theorem fast_index (ps : Pairs) :
    (fun cd => (table ps).get? cd) = index ps := by
  funext cd
  have step (l : List (Mask × Mask)) (m : Std.HashMap (Mask × Mask) ℕ) (i : ℕ) :
      ((l.foldl (fun (map,n) t => (map.insert t n,n+1)) (m,i)).1)[cd]? =
      (l.foldl (fun (v,n) t => (if t == cd then some n else v,n+1)) (m[cd]?,i)).1 := by
    induction l generalizing m i with
    | nil => rfl
    | cons t l ih =>
      simp only [List.foldl_cons]
      rw [ih,Std.HashMap.getElem?_insert]
  simpa only [table,Triple.scan,index,Array.foldl_toList,Std.HashMap.getElem?_empty,
    Std.HashMap.get?_eq_getElem?] using step ps.toList (∅ : Std.HashMap (Mask × Mask) ℕ) 0

theorem identified (ms : Array Mask) : front ms = (Pivots.rows ms).toArray := by
  rw [front,← fast_index]
  rfl

lemma nn_get {t : Batches.Sparse.Tree} (h : nn t = true) (d j : ℕ) : 0 ≤ get d t j := by
  induction d generalizing t j with
  | zero =>
    cases t with
    | nil => simp
    | node v l r => exact of_decide_eq_true (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp h).1).1
  | succ d ih =>
    cases t with
    | nil => simp
    | node v l r =>
      obtain ⟨⟨_,hl⟩,hr⟩ := by simpa only [nn,Bool.and_eq_true] using h
      rw [Batches.Sparse.Tree.get]
      split
      · exact ih hl _
      · exact ih hr _

theorem positive {w : Witness} {i : ℕ} (ht : w.model.three = true)
    (hg : w.model.geometry = false) (hf : w.model.fixed = none) (hs : w.model.strong = none)
    (hz : 0 ∈ w.model.allowed) (hw : 10 * (nested w.model.allowed).size ≤ 2^12)
    (ok : score w i = true) : PositiveResidual w := by
  let ms := w.model.allowed
  let ps := nested ms
  unfold score at ok
  dsimp only at ok
  generalize hr : result w = o at ok
  cases o with
  | none => contradiction
  | some t =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hn,hi⟩,hp⟩,hc⟩ := ok
    have eq := Batches.Sparse.Tree.replay_eq hw (front ms) #[] w.multipliers
    change replayResidual _ _ _ _ = (result w).map _ at eq
    rw [hr,Option.map_some] at eq
    unfold PositiveResidual
    rw [buildSystem,ite_eq_left ht,program]
    simp only [slots,hs,size_blocks,equations,hf,restrictions,hg,Bool.false_eq_true,↓reduceIte]
    refine ⟨vector 12 (10 * ps.size) t,?_,?_,?_⟩
    · rw [Pivots.numbering hz]
      rw [identified] at eq
      simpa [ps,ms] using Batches.Sparse.replay_normalized eq
    · intro z hz'
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp (show z ∈ (List.range (10*ps.size)).map (get 12 t) by
        simpa [vector,ps,ms] using hz')
      exact nn_get hn _ _
    · intro p hp'
      refine ⟨i,hi,by rw [at_vector hi]; exact hp,?_⟩
      have hi' : i < (blocks ps).size := by simpa only [size_blocks] using hi
      rw [getElem!_pos _ i hi',block ps i hi']
      exact Array.all_eq_true'.mp hc p (by simpa using hp')

/-! A binary search by the bits of a pair of ten-bit masks. Zero-based
positions are stored as options, so index zero and absence are distinct. -/
namespace Directory

inductive Book where
  | empty
  | item (i : ℕ)
  | fork (left right : Book)

def left : Book → Book | .fork a _ => a | _ => .empty
def right : Book → Book | .fork _ b => b | _ => .empty
def value : Book → Option ℕ | .item i => some i | _ => none

def query : ℕ → Book → ℕ → Option ℕ
  | 0,b,_ => value b
  | d+1,b,k => query d (if k % 2 = 0 then left b else right b) (k/2)

def set : ℕ → Book → ℕ → ℕ → Book
  | 0,_,_,n => .item n
  | d+1,b,k,n =>
    if k % 2 = 0 then .fork (set d (left b) (k/2) n) (right b)
    else .fork (left b) (set d (right b) (k/2) n)

lemma empty (d k : ℕ) : query d .empty k = none := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp [query,left,right,ih]

lemma placed {d i j : ℕ} (b : Book) (n : ℕ) (hi : i < 2^d) (hj : j < 2^d) :
    query d (set d b i n) j = if i = j then some n else query d b j := by
  induction d generalizing b i j with
  | zero =>
    simp only [pow_zero] at hi hj
    have h : i = j := by omega
    simp [h,query,set,value]
  | succ d ih =>
    rw [pow_succ] at hi hj
    have a : i/2 < 2^d := by omega
    have c : j/2 < 2^d := by omega
    by_cases hx : i % 2 = 0 <;> by_cases hy : j % 2 = 0
    · have e : i/2 = j/2 ↔ i = j := by omega
      simp [set,query,hx,hy,left,ih _ a c,e]
    · simp [set,query,hx,hy,right,show i ≠ j by omega]
    · simp [set,query,hx,hy,left,show i ≠ j by omega]
    · have e : i/2 = j/2 ↔ i = j := by omega
      simp [set,query,hx,hy,right,ih _ a c,e]

def small (p : Mask × Mask) : Bool := p.1 < 1024 && p.2 < 1024
def key (p : Mask × Mask) : ℕ := 1024 * p.1 + p.2

private lemma pack_bound (i j : ℕ) (hi : i < 1024) (hj : j < 1024) :
    1024 * i + j < 1048576 := by omega

private lemma pack_unique (a b c d : ℕ) (hb : b < 1024) (hd : d < 1024) :
    1024*a + b = 1024*c + d ↔ a = c ∧ b = d := by omega

lemma fits {p : Mask × Mask} (hp : small p) : key p < 2^20 := by
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at hp
  exact pack_bound _ _ hp.1 hp.2

lemma injective {p q : Mask × Mask} (hp : small p) (hq : small q) :
    key p = key q ↔ p = q := by
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at hp hq
  exact (pack_unique _ _ _ _ hp.2 hq.2).trans Prod.ext_iff.symm

def update (bn : Book × ℕ) (p : Mask × Mask) :=
  (if small p then set 20 bn.1 (key p) bn.2 else bn.1,bn.2+1)

def find (ps : Pairs) (p : Mask × Mask) :=
  if small p then query 20 (ps.toList.foldl update (.empty,0)).1 (key p) else index ps p

/-- Exact even for repeated and out-of-range masks. -/
theorem correct (ps : Pairs) : find ps = index ps := by
  funext p
  unfold find
  split
  · rename_i hp
    have run (l : List (Mask × Mask)) (b : Book) (n : ℕ) :
        query 20 (l.foldl update (b,n)).1 (key p) =
        (l.foldl (fun (v,n) t => (if t == p then some n else v,n+1))
          (query 20 b (key p),n)).1 := by
      induction l generalizing b n with
      | nil => rfl
      | cons t l ih =>
        simp only [List.foldl_cons,update]
        rw [ih]
        by_cases ht : small t = true
        · rw [ite_eq_left ht,placed _ _ (fits ht) (fits hp)]
          simp only [injective ht hp,beq_iff_eq]
        · have hne : t ≠ p := by rintro rfl; contradiction
          simp [ht,hne]
    simpa only [index,empty] using run ps.toList .empty 0
  · rfl

end Directory

def quick (ms : Array Mask) : Array Row :=
  (raw ms (insert (Directory.find (nested ms)))).toArray

theorem quick_eq (ms : Array Mask) : quick ms = front ms := by rw [quick,Directory.correct]; rfl

/-- A list of strictly positive coordinates; each claim only needs
one of them. In particular the list need not exhaust the support. -/
def covers (w : Witness) (js : List ℕ) (t : Batches.Sparse.Tree) : Bool :=
  let ps := nested w.model.allowed
  nn t && (js.all fun i => i < 10 * ps.size && 0 < get 12 t i) &&
    w.claims.all (fun p => js.any fun i =>
      axisActive (oriented p) ⟨ps[i/10]!.1,some ps[i/10]!.2⟩)

def visit (w : Witness) : Option Batches.Sparse.Tree :=
  let a := quick w.model.allowed
  Sorted.walk 12 (10 * (nested w.model.allowed).size) a.size w.multipliers.toList 0 a.toList .nil

def test (w : Witness) (js : List ℕ) := (visit w).any (covers w js)

theorem positiveMany {w : Witness} {js : List ℕ} (ht : w.model.three = true)
    (hg : w.model.geometry = false) (hf : w.model.fixed = none) (hs : w.model.strong = none)
    (hz : 0 ∈ w.model.allowed) (hw : 10 * (nested w.model.allowed).size ≤ 2^12)
    (ok : test w js = true) : PositiveResidual w := by
  let ms := w.model.allowed
  let ps := nested ms
  unfold test at ok
  cases hr : visit w with
  | none => simp [hr] at ok
  | some t =>
    simp only [hr,Option.any_some,covers,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hn,hj⟩,hc⟩ := ok
    have eq : replayResidual (10*ps.size) (front ms) #[] w.multipliers =
        some (vector 12 (10*ps.size) t) := by
      apply Sorted.checked hw
      simpa only [visit,quick_eq,ms,Array.toList_empty,List.append_nil] using hr
    unfold PositiveResidual
    rw [buildSystem,ite_eq_left ht,program]
    simp only [slots,hs,size_blocks,equations,hf,restrictions,hg,Bool.false_eq_true,↓reduceIte]
    refine ⟨vector 12 (10*ps.size) t,?_,?_,?_⟩
    · rw [Pivots.numbering hz]
      rw [identified] at eq
      simpa [ps,ms] using Batches.Sparse.replay_normalized eq
    · intro z hz'
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp (show z ∈ (List.range (10*ps.size)).map (get 12 t) by
        simpa [vector,ps,ms] using hz')
      exact nn_get hn _ _
    · intro p hp
      obtain ⟨i,hi,ha⟩ := List.any_eq_true.mp (Array.all_eq_true'.mp hc p (by simpa using hp))
      obtain ⟨hb,hp'⟩ := hj i hi
      refine ⟨i,hb,by rw [at_vector hb]; exact hp',?_⟩
      have hi' : i < (blocks ps).size := by simpa only [size_blocks] using hb
      rw [getElem!_pos _ i hi',block ps i hi']
      exact ha

def arithmetic (w : Witness) (js : List ℕ) : Bool :=
  let ps := nested w.model.allowed
  (visit w).any fun t => nn t && js.all fun i => i < 10 * ps.size && 0 < get 12 t i

def activeHere (w : Witness) (js : List ℕ) (p : Claim) : Bool :=
  let ps := nested w.model.allowed
  js.any fun i => axisActive (oriented p) ⟨ps[i/10]!.1,some ps[i/10]!.2⟩

def part (w : Witness) (js : List ℕ) (a b : ℕ) :=
  w.claims.all (activeHere w js) a b

lemma join {w : Witness} {js : List ℕ} {a b c : ℕ}
    (x : part w js a b = true) (y : part w js b c = true) : part w js a c = true := by
  unfold part at *
  rw [Array.all_iff_forall] at *
  intro i hi h
  by_cases e : i < b
  · exact x i hi ⟨h.1,e⟩
  · exact y i hi ⟨le_of_not_gt e,h.2⟩

theorem assemble {w : Witness} {js : List ℕ} {k : ℕ}
    (har : arithmetic w js = true) (sz : w.claims.size = k) (h : part w js 0 k = true) :
    test w js = true := by
  subst k
  unfold arithmetic at har
  unfold test
  cases e : visit w with
  | none => simp [e] at har
  | some t =>
    rw [e] at har
    exact Bool.and_eq_true_iff.mpr ⟨har,h⟩

syntax "scan_axes " num " to " num : tactic
macro_rules
  | `(tactic| scan_axes $a:num to $b:num) => do
    let lo := a.getNat
    let hi := b.getNat
    if hi ≤ lo + 24 then
      `(tactic| decide +kernel)
    else
      let mid := Lean.Syntax.mkNumLit (toString ((lo+hi)/2))
      `(tactic| (refine join (b := $mid) ?_ ?_; scan_axes $a to $mid; scan_axes $mid to $b))

namespace Chunks
open Batches.Sparse Batches.Sparse.Tree

/-- The first admissible index after consuming this prefix. -/
def afterRows (l : List Entry) (base : ℕ) := l.foldl (fun _ x => x.1+1) base

lemma append {d w n : ℕ} {a b : List Entry} {all : List Row} {base : ℕ} {t u z : Tree}
    (x : Sorted.walk d w n a base (all.drop base) t = some u)
    (y : Sorted.walk d w n b (afterRows a base) (all.drop (afterRows a base)) u = some z) :
    Sorted.walk d w n (a ++ b) base (all.drop base) t = some z := by
  induction a generalizing base t with
  | nil =>
    change some t = some u at x
    cases x
    exact y
  | cons e a ih =>
    obtain ⟨i,v⟩ := e
    rw [Sorted.walk] at x
    rw [List.cons_append,Sorted.walk]
    split at x
    · contradiction
    rename_i ok
    rw [ite_eq_right ok]
    have ib : base ≤ i := by
      simp only [Bool.not_eq_true,Bool.or_eq_false_iff,decide_eq_false_iff_not] at ok
      exact Nat.le_of_not_lt ok.1
    rw [List.drop_drop,Nat.add_sub_of_le ib] at x ⊢
    by_cases hi : i < all.length
    · simp only [List.drop_eq_getElem_cons hi] at x ⊢
      change Sorted.walk d w n b (afterRows a (i+1)) (all.drop (afterRows a (i+1))) u = some z at y
      split at x
      · rename_i fits
        rw [ite_eq_left fits]
        split at x
        · rename_i eq
          rw [ite_eq_left eq]
          exact ih x y
        · rename_i ie
          rw [ite_eq_right ie]
          split at x
          · rename_i pos
            rw [ite_eq_left pos]
            exact ih x y
          · contradiction
      · contradiction
    · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hi)] at x
      contradiction

def segment (w : Witness) (a b : ℕ) (t : Tree) : Option Tree :=
  let rs := quick w.model.allowed
  let ws := w.multipliers.toList
  let base := afterRows (ws.take a) 0
  Sorted.walk 12 (10 * (nested w.model.allowed).size) rs.size ((ws.take b).drop a)
    base (rs.toList.drop base) t

lemma extend {w : Witness} {a b : ℕ} {u z : Tree} (le : a ≤ b)
    (x : segment w 0 a .nil = some u) (y : segment w a b u = some z) :
    segment w 0 b .nil = some z := by
  simp only [segment,List.take_zero,List.drop_zero,show afterRows [] 0 = 0 from rfl] at x y ⊢
  have hx := append (all := (quick w.model.allowed).toList) (base := 0) x y
  have eq : (w.multipliers.toList.take a ++ (w.multipliers.toList.take b).drop a) =
      w.multipliers.toList.take b := by
    simpa only [List.take_take,min_eq_left le] using
      List.take_append_drop a (w.multipliers.toList.take b)
  rw [eq] at hx
  exact hx

lemma done {w : Witness} {n : ℕ} {t : Tree} (sz : w.multipliers.size = n)
    (h : segment w 0 n .nil = some t) : visit w = some t := by
  subst n
  have eq : w.multipliers.toList.take w.multipliers.size = w.multipliers.toList :=
    List.take_of_length_le (by simp)
  simpa [segment,visit,afterRows,eq] using h

end Chunks

open Lean in
deriving instance Lean.ToExpr for Batches.Sparse.Tree

/- Quote only a proposed intermediate vector. Each equality to the
previous vector is subsequently rechecked in the kernel. -/
private def hintRows (m : Model) : List Row :=
  let ms := m.allowed
  let idx := table (nested ms)
  raw ms (insert idx.get?)

private def hint (m : Model) (weights : Array Entry) (k : ℕ) :=
  let rs := hintRows m
  Sorted.walk 12 (10 * (nested m.allowed).size) rs.length (weights.toList.take k) 0 rs .nil

open Lean in
elab "prefixTree% " src:ident j:num k:num : term => do
  let (m,weights) ← Hints.input src j.getNat
  let some t := hint m weights k.getNat | throwErrorAt k "replay prefix failed"
  return toExpr t

open Lean in
elab "prefixTrees% " src:ident j:num "[" cuts:num,* "]" : term => do
  let (m, weights) ← Hints.input src j.getNat
  let rs := hintRows m
  let replay := Sorted.walk 12 (10 * (nested m.allowed).size) rs.length
  let some trees := Hints.checkpoints weights (cuts.getElems.map (·.getNat)) rs .nil replay
    | throwErrorAt j "invalid checkpoint range or multiplier"
  return toExpr trees

deriving instance DecidableEq for Batches.Sparse.Tree

/-- The unaugmented three-factor subsystem. We check exhaustiveness by
filtering the original packets, independently of the proposed row cuts. -/
def selected (ws : Array Witness) : List Witness :=
  ws.toList.filter (fun w => w.model.three && !w.model.geometry)

def Part (ws : Array Witness) (n k : ℕ) : Prop :=
  (selected ws).length = n ∧ ((selected ws).map fun w => w.claims.size).sum = k ∧
  ∀ w ∈ selected ws, PositiveResidual w

/- Each line proposes a short list of positive coordinates, the claim count,
and, for long replays, a partition of the multipliers. None of these hints
is trusted. The kernel checks the actual witness, and the wrapper for a
whole packet checks that exactly the intended witnesses were covered. -/
open Lean Elab Command in
elab "plain_case " out:ident " from " ws:ident j:num " axes " js:term:max
    " claims " k:num " cuts " "[" cuts:num,* "]" : command => do
  let wit ← `($ws[$j]!)
  let name (s : String) := mkIdent (out.getId.appendAfter s)
  let mut prev := Lean.Syntax.mkNumLit "0"
  let mut tree ← `(Batches.Sparse.Tree.nil)
  let mut last : Option (TSyntax `term) := none
  let bounds := cuts.getElems
  let values := name "_trees"
  unless bounds.isEmpty do
    elabCommand (← `(private noncomputable def $values : Array Batches.Sparse.Tree :=
      prefixTrees% $ws $j [$cuts,*]))
  for i in [:bounds.size] do
    let b := bounds[i]!
    let index := Syntax.mkNumLit (toString i)
    let next := name s!"_tree_{b.getNat}"
    let step := name s!"_step_{b.getNat}"
    let full := name s!"_full_{b.getNat}"
    elabCommand (← `(private noncomputable def $next : Batches.Sparse.Tree :=
      ($values[$index]?).getD .nil))
    elabCommand (← `(private theorem $step : Chunks.segment $wit $prev $b $tree = some $next := by
      decide +kernel))
    match last with
    | none => last := some (← `($step))
    | some h =>
      elabCommand (← `(private theorem $full : Chunks.segment $wit 0 $b .nil = some $next := by
        exact Chunks.extend (by decide) $h $step))
      last := some (← `($full))
    tree ← `($next)
    prev := b
  let ar := name "_arithmetic"
  match last with
  | none => elabCommand (← `(private theorem $ar : arithmetic $wit $js = true := by
      decide +kernel))
  | some h =>
    elabCommand (← `(private theorem $ar : arithmetic $wit $js = true := by
      have run := Chunks.done (by decide +kernel) $h
      unfold arithmetic
      rw [run]
      decide +kernel))
  elabCommand (← `(private theorem $out : PositiveResidual $wit := by
    refine positiveMany (js := $js) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    apply assemble (k := $k) $ar (by decide +kernel)
    scan_axes 0 to $k))

end FivePointMonotone.Solutions.Orders.Batches.Fast
