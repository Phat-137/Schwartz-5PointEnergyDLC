import FivePointMonotone.TaskStatements.Lifts
import Std.Data.HashMap.Lemmas
import Mathlib.Tactic.Ring
import FivePointMonotone.Solutions.Orders.B03

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank

/-! ## Sparse normalization -/

section
namespace Sparse
open Std HashMap

def value (y : ℕ → ℝ) (l : List Entry) : ℝ := (l.map fun (i,w) => (w:ℝ) * y i).sum

@[simp] lemma cons (y : ℕ → ℝ) (k : ℕ) (w : ℤ) (l : List Entry) :
    value y ((k,w) :: l) = w * y k + value y l := by simp [value]

lemma perm {l r : List Entry} (y : ℕ → ℝ) (h : l.Perm r) : value y l = value y r :=
  (h.map (fun (e : Entry) => (e.2:ℝ) * y e.1)).sum_eq

def bump (a : HashMap ℕ ℤ) (e : Entry) := a.insert e.1 (a.getD e.1 0 + e.2)

/-- Updating a coefficient adds exactly the new contribution, regardless
of the iteration order chosen by the hash table. -/
lemma add (y : ℕ → ℝ) (m : HashMap ℕ ℤ) (k : ℕ) (w : ℤ) :
    value y (bump m (k,w)).toList = value y m.toList + w * y k := by
  unfold bump
  rw [perm y toList_insert_perm,cons]
  simp only [getD_eq_getD_getElem?]
  cases h : m[k]? with
  | none =>
    have he : m.toList.filter (fun e => ¬ k == e.1) = m.toList := by
      apply List.filter_eq_self.mpr
      rintro ⟨j,b⟩ hb
      have hne : k ≠ j := by
        rintro rfl
        exact (by simpa [h] using (mem_toList_iff_getElem?_eq_some.mp hb))
      simp [hne]
    rw [he]
    simp [add_comm]
  | some b =>
    have same : (m.insert k b).Equiv m := by
      apply HashMap.Equiv.of_forall_getElem?_eq
      intro j
      by_cases e : k = j
      · subst j; simp [h]
      · simp [getElem?_insert,e]
    have eq := perm y (same.toList_perm.symm.trans toList_insert_perm)
    rw [cons] at eq
    rw [eq]
    simp only [Option.getD_some,Int.cast_add]
    ring

lemma accumulated (y : ℕ → ℝ) (l : List Entry) (m : HashMap ℕ ℤ) :
    value y (l.foldl bump m).toList = value y m.toList + value y l := by
  induction l generalizing m with
  | nil => simp [value]
  | cons e l ih =>
    obtain ⟨k,w⟩ := e
    rw [List.foldl_cons,ih,add,cons,add_assoc]

lemma entries (r : Row) : (normalized r).toList =
    (r.toList.foldl bump (∅ : HashMap ℕ ℤ)).toList.filter (·.2 != 0) := by
  simp [normalized,Array.foldl_toList]
  rfl

lemma drop_zero (y : ℕ → ℝ) (l : List Entry) :
    value y (l.filter (·.2 != 0)) = value y l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨k,w⟩ := e
    by_cases h : w = 0 <;> simp [h,ih]

theorem normalize (y : ℕ → ℝ) (r : Row) : rowValue (normalized r) y = rowValue r y := by
  change value y (normalized r).toList = value y r.toList
  rw [entries,drop_zero,accumulated]
  simp [value]

theorem support {P : ℕ → Prop} {r : Row} (hr : ∀ e ∈ r.toList, P e.1) :
    ∀ e ∈ (normalized r).toList, P e.1 := by
  have aux (l : List Entry) (m : HashMap ℕ ℤ) (hl : ∀ e ∈ l, P e.1)
      (hm : ∀ e ∈ m.toList, P e.1) : ∀ e ∈ (l.foldl bump m).toList, P e.1 := by
    induction l generalizing m with
    | nil => exact hm
    | cons e l ih =>
      apply ih _ (fun a ha => hl a (List.mem_cons_of_mem _ ha))
      intro a ha
      unfold bump at ha
      rcases List.mem_cons.mp (toList_insert_perm.mem_iff.mp ha) with rfl | h
      · exact hl e List.mem_cons_self
      · exact hm _ (List.mem_filter.mp h).1
  rw [entries]
  exact fun e he => aux _ _ hr (by simp) e (List.mem_filter.mp he).1

@[simp] lemma push (y : ℕ → ℝ) (r : Row) (i : ℕ) (w : ℤ) :
    rowValue (r.push (i,w)) y = rowValue r y + w * y i := by simp [rowValue]

end Sparse

end

/-! ## Lookup tables and blocks of ten coordinates -/

section
@[elab_as_elim] theorem byPush {α : Type} {motive : Array α → Prop}
    (xs : Array α) (empty : motive #[]) (push : ∀ xs x, motive xs → motive (xs.push x)) :
    motive xs := by
  obtain ⟨l⟩ := xs
  induction l using List.reverseRecOn with
  | nil => exact empty
  | append_singleton l x ih => simpa [Array.push,List.concat_eq_append] using push ⟨l⟩ x ih

section
open Std
variable {α : Type} [BEq α] [Hashable α]

def scan (xs : Array α) :=
  xs.foldl (fun (map,i) x => (map.insert x i,i+1)) ((∅ : HashMap α ℕ),0)

def table (xs : Array α) := (scan xs).1

lemma count (xs : Array α) : (scan xs).2 = xs.size := by
  induction xs using byPush with
  | empty => rfl
  | push xs x ih =>
    unfold scan at *
    rw [Array.foldl_push,Array.size_push]
    exact congrArg Nat.succ ih

/-- Correct even with repetitions. We only need an occurrence, not the first one. -/
lemma lookup [LawfulBEq α] [Inhabited α] (xs : Array α) (x : α) :
    match (table xs)[x]? with
    | some i => i < xs.size ∧ xs[i]! = x
    | none => x ∉ xs := by
  induction xs using byPush with
  | empty =>
    change match (∅ : HashMap α ℕ)[x]? with
      | some i => i < (#[] : Array α).size ∧ (#[ ] : Array α)[i]! = x
      | none => x ∉ (#[] : Array α)
    simp
  | push xs z ih =>
    have step : table (xs.push z) = (table xs).insert z xs.size := by
      rw [← count xs]
      unfold table scan
      rw [Array.foldl_push]
    rw [step, HashMap.getElem?_insert]
    by_cases e : z = x
    · subst z
      simp
    · simp only [beq_eq_false_iff_ne.mpr e, Bool.false_eq_true, ↓reduceIte]
      cases h : (table xs)[x]? with
      | none => simp [h] at ih; simpa [Ne.symm e] using ih
      | some i =>
        simp [h] at ih
        have hi := ih.1
        have hi' : i < (xs.push z).size := by simp; omega
        exact ⟨hi', by rw [getElem!_pos (xs.push z) i hi',Array.getElem_push_lt hi,
          ← getElem!_pos xs i hi,ih.2]⟩

lemma locate [LawfulBEq α] [Inhabited α] {xs : Array α} {x : α} (hx : x ∈ xs) :
    (table xs).getD x 0 < xs.size ∧ xs[(table xs).getD x 0]! = x := by
  have h := lookup xs x
  rw [HashMap.getD_eq_getD_getElem?]
  cases e : (table xs)[x]? <;> simp [e,hx] at h ⊢
  exact h
end

def proper (ms : Array Mask) := ms.filter (· != full)
def nested (ms : Array Mask) : Array (Mask × Mask) :=
  ms.flatMap fun c => ((proper ms).filter (fun d => subset c d || subset d c)).map fun d => (c,d)

def blocks (ps : Array (Mask × Mask)) : Array Axis :=
  ps.flatMap fun (c,d) => Array.replicate 10 {c, d := some d}

lemma size_blocks (ps : Array (Mask × Mask)) : (blocks ps).size = 10 * ps.size := by
  induction ps using byPush with
  | empty => rfl
  | push ps x ih =>
    unfold blocks at *
    rw [Array.flatMap_push,Array.size_append,Array.size_replicate,ih,Array.size_push,Nat.mul_succ]

lemma block (ps : Array (Mask × Mask)) (j : ℕ) (hj : j < (blocks ps).size) :
    (blocks ps)[j] = ⟨ps[j/10]!.1,some ps[j/10]!.2⟩ := by
  induction ps using byPush with
  | empty => simp [blocks] at hj
  | push ps x ih =>
    have he : blocks (ps.push x) = blocks ps ++ Array.replicate 10 ⟨x.1,some x.2⟩ := by
      simp [blocks]
    rw [size_blocks,Array.size_push] at hj
    have hi : j / 10 < (ps.push x).size := by rw [Array.size_push]; omega
    rw [getElem!_pos (ps.push x) (j/10) hi]
    by_cases h : j < (blocks ps).size
    · have hi' : j / 10 < ps.size := by rw [size_blocks] at h; omega
      simp only [he,Array.getElem_append_left h,Array.getElem_push_lt hi',ih h,
        getElem!_pos ps (j/10) hi']
    · have hi' : j / 10 = ps.size := by rw [size_blocks] at h; omega
      simp only [he,Array.getElem_append_right (le_of_not_gt h),Array.getElem_replicate,
        hi',Array.getElem_push_eq]

lemma mem_nested {ms : Array Mask} {c d : Mask} :
    (c,d) ∈ nested ms ↔ c ∈ ms ∧ d ∈ proper ms ∧ (subset c d || subset d c) = true := by
  simp [nested]

end

/-! ## The chain of active masks -/

section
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

/-! ## The point and its exact support -/

section
def first (e : Edge) : Vertex := ⟨edges[e]!.1 % 5,by omega⟩
def second (e : Edge) : Vertex := ⟨edges[e]!.2 % 5,by omega⟩

lemma ends {e : ℕ} (he : e < 10) : first e < second e ∧ edge (first e) (second e) = e :=
  (by decide : ∀ i : Fin 10, first i < second i ∧ edge (first i) (second i) = i) ⟨e,he⟩

lemma ordered (i j : Vertex) (hij : i < j) :
    first (edge i j) = i ∧ second (edge i j) = j :=
  (by decide : ∀ a b : Vertex, a < b → first (edge a b) = a ∧ second (edge a b) = b) i j hij

lemma swap (i j : ℕ) : edge i j = edge j i := by simp [edge,min_comm,max_comm]

def put (ms : Array Mask) (r : Row) (c : Mask) (e : Edge) (d : Mask) (w : ℤ) : Row :=
  match ((table (nested ms)).get? (c,d)).map (fun i => 10*i+e) with
  | some k => r.push (k,w)
  | none => r

def slots (ms : Array Mask) (strong : Option ℕ) : Array Axis :=
  match strong with
  | some _ => (blocks (nested ms)).push ⟨0,none⟩
  | none => blocks (nested ms)

def Supported (a : Array Axis) (q : RankOrder) (y : ℕ → ℝ) : Prop :=
  ∀ j, ∀ hj : j < a.size, 0 ≤ y j ∧
    (axisActive q a[j] = true → 0 < y j) ∧ (axisActive q a[j] = false → y j = 0)

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)

namespace Lift

def P (e : Edge) := plucker L.gale.data (first e) (second e)

lemma p_pos {e : ℕ} (he : e < 10) : 0 < L.P e := L.gale.positive _ _ (ends he).1

lemma p_ordered (i j : Vertex) (h : i < j) : L.P (edge i j) = plucker L.gale.data i j := by
  rw [P,(ordered i j h).1,(ordered i j h).2]

lemma signed (i j : Vertex) (h : i ≠ j) :
    sign i j * L.P (edge i j) = plucker L.gale.data i j := by
  rcases lt_or_gt_of_ne h with h|h
  · simp [sign,show i.val < j.val from h,L.p_ordered i j h]
  · rw [swap,L.p_ordered j i h]
    simp [sign,show ¬i.val < j.val from not_lt.mpr h.le,plucker]
    ring

def coord (c : Mask) (e : Edge) (d : Mask) := L.pre.h c * L.P e * L.pre.v d

def point (δ : ℝ) (j : ℕ) : ℝ :=
  let ps := nested m.allowed
  if j < (blocks ps).size then L.coord ps[j/10]!.1 (j%10) ps[j/10]!.2 else δ

@[simp] lemma slack (δ : ℝ) : L.point δ (blocks (nested m.allowed)).size = δ := by
  simp [point]

/-- All omitted entries vanish. In particular this holds even for arguments
outside the model's list of masks. -/
lemma eval_put (δ : ℝ) (r : Row) (c : Mask) {e : ℕ} (he : e < 10) (d : Mask) (w : ℤ) :
    rowValue (put m.allowed r c e d w) (L.point δ) =
      rowValue r (L.point δ) + w * L.coord c e d := by
  have h := lookup (nested m.allowed) (c,d)
  rw [put,Std.HashMap.get?_eq_getElem?]
  cases hi : (table (nested m.allowed))[(c,d)]? with
  | none =>
    simp only [hi] at h
    have z : L.pre.h c = 0 ∨ L.pre.v d = 0 := by
      by_contra! nz
      exact h (L.live nz.1 nz.2)
    rcases z with z|z <;> simp [coord,z]
  | some i =>
    simp only [hi] at h
    have k : 10*i+e < (blocks (nested m.allowed)).size := by rw [size_blocks]; omega
    simp only [Option.map_some,Sparse.push]
    rw [show L.point δ (10*i+e) = L.coord c e d by
      simp only [point,k,↓reduceIte,show (10*i+e)/10=i by omega,show (10*i+e)%10=e by omega,h.2]]

lemma supported (δ : ℝ) (hd : 0 < δ) : Supported (slots m.allowed m.strong) q (L.point δ) := by
  let ps := nested m.allowed
  have aux : Supported (blocks ps) q (L.point δ) := by
    intro j hj
    rw [block ps j hj]
    have hi : j/10 < ps.size := by rw [size_blocks] at hj; omega
    have hm : ps[j/10]! ∈ nested m.allowed := by
      rw [getElem!_pos ps _ hi]
      exact Array.getElem_mem _
    have hd' := (Array.mem_filter.mp (mem_nested.mp hm).2.1).2
    let c := ps[j/10]!.1
    let d := ps[j/10]!.2
    have ne : d ≠ full := bne_iff_ne.mp hd'
    have hc := (L.pre.distanceSupport c).1
    have hv := (L.pre.forceSupport d).1
    have hp := L.p_pos (e := j%10) (Nat.mod_lt _ (by decide))
    have nn : 0 ≤ L.point δ j := by
      rw [show L.point δ j = L.pre.h c * L.P (j%10) * L.pre.v d from ite_eq_left hj]
      exact mul_nonneg (mul_nonneg hc hp.le) hv
    have eq : 0 < L.point δ j ↔ axisActive q ⟨c,some d⟩ = true := by
      rw [show L.point δ j = L.pre.h c * L.P (j%10) * L.pre.v d from ite_eq_left hj]
      simp only [axisActive,Bool.and_eq_true,← (L.pre.distanceSupport c).2]
      constructor
      · intro h
        have h1 := pos_of_mul_pos_left h hv
        have h2 := pos_of_mul_pos_right h (mul_nonneg hc hp.le)
        exact ⟨pos_of_mul_pos_left h1 hp.le,((L.pre.forceSupport d).2.mp h2).1⟩
      · rintro ⟨a,b⟩
        exact mul_pos (mul_pos a hp) ((L.pre.forceSupport d).2.mpr ⟨b,ne⟩)
    exact ⟨nn,eq.mpr,fun h => le_antisymm (le_of_not_gt fun hpos => by
      have ht := eq.mp hpos; rw [h] at ht; contradiction) nn⟩
  unfold slots
  cases m.strong with
  | none => exact aux
  | some _ =>
    intro j hj
    change j < ((blocks ps).push ⟨0,none⟩).size at hj
    rw [Array.size_push] at hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|h
    · simp [ps,slack,hd,hd.le,axisActive,zero_mem]
    · rw [Array.getElem_push_lt h]
      exact aux j h

end Lift

end

/-! ## Evaluating folds of sparse rows -/

section
section
variable {α β : Type}

lemma collect (y : ℕ → ℝ) (xs : List α) (step : Row → α → Row)
    (p : α → Bool) (u : α → ℝ) (b : ℝ)
    (h : ∀ r a, a ∈ xs → rowValue (step r a) y =
      rowValue r y + (if p a then u a * b else 0)) (r : Row) :
    rowValue (xs.foldl step r) y = rowValue r y + ((xs.filter p).map u).sum * b := by
  induction xs generalizing r with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih (fun s x hx => h s x (List.mem_cons_of_mem a hx)),h _ _ List.mem_cons_self]
    cases hp : p a <;> simp [hp,add_mul,add_assoc]

lemma gather (y : ℕ → ℝ) (xs : Array α) (step : Row → α → Row)
    (p : α → Bool) (u : α → ℝ) (b : ℝ)
    (h : ∀ r a, a ∈ xs → rowValue (step r a) y =
      rowValue r y + (if p a then u a * b else 0)) (r : Row) :
    rowValue (xs.foldl step r) y = rowValue r y + ((xs.toList.filter p).map u).sum * b := by
  rw [← Array.foldl_toList]
  exact collect _ _ _ _ _ _ (fun r a ha => h r a (by simpa using ha)) _

lemma total (y : ℕ → ℝ) (xs : List α) (step : Row → α → Row)
    (u : α → ℝ) (h : ∀ r a, a ∈ xs → rowValue (step r a) y = rowValue r y + u a) (r : Row) :
    rowValue (xs.foldl step r) y = rowValue r y + (xs.map u).sum := by
  simpa using collect y xs step (fun _ => true) u 1 (by simpa) r

lemma preserve (P : β → Prop) (xs : List α) (step : β → α → β)
    (h : ∀ b, P b → ∀ a ∈ xs, P (step b a)) {b : β} (hb : P b) :
    P (xs.foldl step b) := by
  induction xs generalizing b with
  | nil => exact hb
  | cons x xs ih =>
    exact ih (fun c hc a ha => h c hc a (List.mem_cons_of_mem _ ha))
      (h b hb x List.mem_cons_self)

lemma preserveA (P : β → Prop) (xs : Array α) (step : β → α → β)
    (h : ∀ b, P b → ∀ a ∈ xs, P (step b a)) {b : β} (hb : P b) :
    P (xs.foldl step b) := by
  rw [← Array.foldl_toList]
  exact preserve _ _ _ (fun c hc a ha => h c hc a (by simpa using ha)) hb

lemma branch (p : Prop) [Decidable p] (a b : α) :
    (if p then (pure (ForInStep.yield a) : Id (ForInStep α)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if p then a else b)) := by split <;> rfl
end

@[simp] lemma val_empty (y : ℕ → ℝ) : rowValue #[] y = 0 := by simp [rowValue]

def validRows (p : Row → Prop) (rs : Array Row) : Prop := ∀ r ∈ rs.toList, p r

def addRow (rs : Array Row) (r : Row) := if !r.isEmpty then rs.push r else rs

lemma inserted {p : Row → Prop} {rs : Array Row} {r : Row}
    (h : validRows p rs) (hr : p r) : validRows p (rs.push r) := by
  intro a ha
  simp only [Array.toList_push,List.mem_append,List.mem_singleton] at ha
  rcases ha with ha|rfl
  · exact h _ ha
  · exact hr

lemma added {p : Row → Prop} {rs : Array Row} {r : Row}
    (h : validRows p rs) (hr : p r) : validRows p (addRow rs r) := by
  unfold addRow
  split
  · exact inserted h hr
  · exact h

def vertex (k : ℕ) : Vertex := ⟨k%5,by omega⟩

@[simp] lemma vertex_val (k : Vertex) : vertex k = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)

lemma as_vertex {k : ℕ} (h : k ∈ vertices) : ∃ i : Vertex, i.val = k :=
  ⟨⟨k,List.mem_range.mp h⟩,rfl⟩

lemma sum_vertices (u : Vertex → ℝ) : (vertices.map fun k => u (vertex k)).sum = ∑ k, u k := by
  change (List.ofFn u).sum = _
  exact Fin.sum_ofFn u

lemma scan_vertices (y : ℕ → ℝ) (step : Row → ℕ → Row) (u : Vertex → ℝ)
    (h : ∀ r (a : Vertex), rowValue (step r a) y = rowValue r y + u a) (r : Row) :
    rowValue (vertices.foldl step r) y = rowValue r y + ∑ a, u a := by
  rw [← sum_vertices]
  apply total
  intro b k hk
  obtain ⟨i,rfl⟩ := as_vertex hk
  rw [vertex_val]
  exact h b i

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)
namespace Lift

def scale := deriv f ((List.range 10).foldl (fun t e => max t (edgeInner X e)) (-1))

lemma gram (i j : Vertex) (h : i ≠ j) :
    ((m.allowed.toList.filter fun c => hasEdge c (edge i j)).map L.pre.h).sum = 1 - ip X i j := by
  have hg := L.pre.gram i j
  rw [L.pre.distanceEmpty,ite_eq_right h] at hg
  rw [L.sum_h]
  linarith

lemma forces (i j : Vertex) (h : i ≠ j) :
    (((proper m.allowed).toList.filter fun c => !hasEdge c (edge i j)).map L.pre.v).sum =
    force f X i j / scale (f := f) (X := X) := by
  rw [L.sum_v]
  exact (L.pre.force i j h).symm

end Lift

end

end
end FivePointMonotone.Solutions.Orders.Triple
