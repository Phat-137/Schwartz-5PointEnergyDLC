import FivePointMonotone.TaskStatements.Lifts
import FivePointMonotone.Solutions.Geometry.G10
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FinCases

namespace FivePointMonotone.Solutions.Orders
open FivePointMonotone.Geometry FivePointMonotone.OrderCertificate FivePointMonotone.Foundation
open Equiv FivePointMonotone.Solutions.Geometry
noncomputable section

namespace Rank

/-- Zero-based compression of ties, with no unused level. -/
structure Consecutive (q : RankOrder) : Prop where
  size : q.size = 10
  bound : ∀ e < 10, q[e]! < 10
  covers : ∀ e < 10, ∀ t ≤ q[e]!, ∃ k < 10, q[k]! = t

theorem compress (X : Config) : ∃ q, Consecutive q ∧ Realizes X q := by
  classical
  let s := Finset.univ.image (fun e : Fin 10 => edgeInner X e)
  let v : Fin 10 → s := fun e => ⟨edgeInner X e,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩⟩
  let r := (s.orderIsoOfFin rfl).symm
  let q := Array.ofFn (fun e : Fin 10 => (r (v e)).val)
  have size : q.size = 10 := by simp [q]
  have atq (e : ℕ) (he : e < 10) : q[e]! = (r (v ⟨e,he⟩)).val := by
    rw [getElem!_pos q e (by omega)]
    simp [q]
  refine ⟨q,⟨size,?_,?_⟩,?_⟩
  · have h : s.card ≤ 10 := Finset.card_image_le.trans (by simp)
    intro e he
    rw [atq e he]
    exact (r (v ⟨e,he⟩)).isLt.trans_le h
  · intro e he t ht
    rw [atq e he] at ht
    let i : Fin s.card := ⟨t,ht.trans_lt (r (v ⟨e,he⟩)).isLt⟩
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (r.symm i).property
    have eq : v k = r.symm i := Subtype.ext hk
    exact ⟨k,k.isLt,(atq _ k.isLt).trans (by rw [Fin.eta,eq,r.apply_symm_apply])⟩
  · intro e he k hk
    rw [atq e he,atq k hk]
    exact (r.lt_iff_lt (x := v ⟨e,he⟩) (y := v ⟨k,hk⟩)).symm

def step (q : RankOrder) (n c : ℕ) : ℕ :=
  (List.range 10).foldl (fun b e => if q[e]! = n then b ||| (1 <<< e) else b) c

def cut (q : RankOrder) : ℕ → Mask
  | 0 => 0
  | n+1 => step q n (cut q n)

lemma step_bit (q : RankOrder) (n c i : ℕ) :
    (step q n c).testBit i = true ↔ c.testBit i = true ∨ i < 10 ∧ q[i]! = n := by
  suffices aux : ∀ (l : List ℕ) (a : ℕ),
      (l.foldl (fun b e => if q[e]! = n then b ||| (1 <<< e) else b) a).testBit i = true ↔
        a.testBit i = true ∨ i ∈ l ∧ q[i]! = n by
    simpa [step] using aux (List.range 10) c
  intro l
  induction l with
  | nil => simp
  | cons e l ih =>
    intro a
    rw [List.foldl_cons,ih,List.mem_cons]
    by_cases he : q[e]! = n
    · simp only [he, ↓reduceIte, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq]
      grind
    · rw [ite_eq_right he]
      grind

theorem cut_bit (q : RankOrder) (n i : ℕ) :
    (cut q n).testBit i = true ↔ i < 10 ∧ q[i]! < n := by
  induction n with
  | zero => simp [cut]
  | succ n ih =>
    rw [cut,step_bit,ih]
    omega

/-- Both imperative loops compute the list of successive strict sublevel sets.
This identity does not need a size bound, a rank bound or absence of gaps. -/
theorem chain_eq (q : RankOrder) :
    chain q = ((List.range (q.foldl max 0 + 2)).map (cut q)).toArray := by
  have branch (p : Prop) [Decidable p] (a b : ℕ) :
      (if p then (pure (ForInStep.yield a) : Id (ForInStep ℕ)) else pure (ForInStep.yield b)) =
        pure (ForInStep.yield (if p then a else b)) := by split <;> rfl
  have iter (n : ℕ) :
      (List.range n).foldl (fun z : Array ℕ × ℕ => fun a =>
        let c := step q a z.2
        (z.1.push c,c)) (#[0],0) = (((List.range (n+1)).map (cut q)).toArray,cut q n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,ih,List.range_succ (n := n+1)]
      simp [cut]
  have h := congrArg Prod.fst (iter (q.foldl max 0 + 1))
  simpa [chain,branch,← List.range_eq_range',List.idRun_foldlM,step] using h

lemma Consecutive.valid {q : RankOrder} (h : Consecutive q) : validRank q = true := by
  have hq := h.size
  have hn : q ≠ #[] := by intro e; simp [e] at hq
  let m := q.foldl max 0
  have hm : m = q.max hn := by simp [m,Array.foldl_max_eq_max hn]
  have upper (i : ℕ) (hi : i < 10) : q[i]! ≤ m := by
    rw [hm,getElem!_pos q i (by omega)]
    exact Array.le_max_of_mem (Array.getElem_mem _)
  have hit (n : ℕ) (hn' : n ≤ m) : ∃ k < 10, q[k]! = n := by
    obtain ⟨i,hi,hei⟩ := Array.mem_iff_getElem.mp (Array.max_mem hn)
    apply h.covers i (by omega) n
    rw [getElem!_pos q i hi,hei,← hm]
    exact hn'
  have last : cut q (m+1) = full := by
    apply Nat.eq_of_testBit_eq
    intro i
    change _ = (2^10-1 : ℕ).testBit i
    rw [Nat.testBit_two_pow_sub_one]
    apply Bool.eq_iff_iff.mpr
    rw [cut_bit,decide_eq_true_eq]
    exact ⟨And.left,fun hi => ⟨hi,Nat.lt_succ_of_le (upper i hi)⟩⟩
  have strict (n : ℕ) (hs : n ≤ m) : cut q n < cut q (n+1) := by
    have le : cut q n ≤ cut q (n+1) := Nat.le_of_testBit fun i hi => by
      rw [cut_bit] at hi ⊢
      exact ⟨hi.1,hi.2.trans (Nat.lt_succ_self _)⟩
    apply lt_of_le_of_ne le
    intro e
    obtain ⟨k,hk,eq⟩ := hit n hs
    have hv := (cut_bit q (n+1) k).mpr ⟨hk,by omega⟩
    rw [← e,cut_bit] at hv
    omega
  have size : (chain q).size = m+2 := by simp [chain_eq,m]
  have atc (i : ℕ) (hi : i < m+2) : (chain q)[i]! = cut q i := by
    rw [chain_eq]
    simp [show i < q.foldl max 0 + 2 from hi]
  simp only [validRank,sortedMasks,Bool.and_eq_true,beq_iff_eq,Array.all_eq_true,
    List.all_eq_true,List.mem_range,decide_eq_true_eq]
  refine ⟨⟨hq,?_⟩,⟨?_,?_⟩,?_⟩
  · intro i hi
    simpa only [getElem!_pos q i hi] using h.bound i (by omega)
  · intro i hi
    rw [atc i (by omega),atc (i+1) (by omega)]
    exact strict i (by omega)
  · simp [chain_eq,cut]
  · rw [Array.back?_eq_getElem?,size,show m+2-1=m+1 by omega,getElem?_pos _ _ (by omega)]
    rw [← getElem!_pos (chain q) (m+1) (show m+1 < (chain q).size by omega),atc _ (by omega),last]

def rank (q : RankOrder) (i j : Vertex) := q[edge i j]!

lemma edge_ok (i j : Vertex) (h : i ≠ j) : edge i j < 10 :=
  (by decide : ∀ a b : Vertex, a ≠ b → edge a b < 10) i j h

lemma edge_ip (X : Config) (i j : Vertex) (h : i ≠ j) :
    edgeInner X (edge i j) = ip X i j := by
  have sym (a b) : ip X a b = ip X b a := by unfold ip dot; simp [mul_comm]
  fin_cases i <;> fin_cases j <;> first | rfl | exact sym _ _ | exact (h rfl).elim

lemma ranks {X : Config} {q : RankOrder} (hr : Realizes X q) : RealizesRanks X (rank q) := by
  have cmp (i j k l : Vertex) (hi : i ≠ j) (hk : k ≠ l) :
      rank q i j < rank q k l ↔ ip X i j < ip X k l := by
    rw [← edge_ip X i j hi, ← edge_ip X k l hk]
    exact (hr _ (edge_ok i j hi) _ (edge_ok k l hk)).symm
  intro i j k l hi hk
  refine ⟨cmp i j k l hi hk,?_⟩
  have a := cmp i j k l hi hk
  have b := cmp k l i j hk hi
  grind

/-- The permutation of unordered edges induced by reversing the five vertices. -/
def revEdge (e : Fin 10) : Fin 10 :=
  ![9,8,6,3,7,5,2,4,1,0] e

lemma rev_rev (e : Fin 10) : revEdge (revEdge e) = e :=
  (by decide : ∀ k, revEdge (revEdge k) = k) e

lemma op_size (q : RankOrder) : (opposite q).size = 10 := by
  simp [opposite,oriented]
  rfl

lemma op_get (q : RankOrder) (e : Fin 10) : (opposite q)[e.val]! = q[(revEdge e).val]! := by
  rw [getElem!_pos (opposite q) e.val (by rw [op_size]; exact e.isLt)]
  simp only [opposite, oriented, ↓reduceIte, Array.getElem_map, List.getElem_toArray]
  fin_cases e <;> rfl

lemma op_ip (X : Config) (e : Fin 10) :
    edgeInner (fun i => X i.rev) e = edgeInner X (revEdge e) := by
  have sym (i j) : ip X i j = ip X j i := by unfold ip dot; simp [mul_comm]
  fin_cases e <;> exact sym _ _

lemma reverse {X : Config} {q : RankOrder} (h : Consecutive q) (hr : Realizes X q) :
    Consecutive (opposite q) ∧ Realizes (fun i => X i.rev) (opposite q) := by
  refine ⟨⟨op_size q,?_,?_⟩,?_⟩
  · intro e he
    rw [op_get q ⟨e,he⟩]
    exact h.bound _ (revEdge _).isLt
  · intro e he n hn
    rw [op_get q ⟨e,he⟩] at hn
    obtain ⟨k,hk,hkn⟩ := h.covers _ (revEdge ⟨e,he⟩).isLt n hn
    refine ⟨_,(revEdge ⟨k,hk⟩).isLt,?_⟩
    rw [op_get,rev_rev]
    exact hkn
  · intro e he k hk
    rw [op_get q ⟨e,he⟩,op_get q ⟨k,hk⟩,op_ip X ⟨e,he⟩,op_ip X ⟨k,hk⟩]
    exact hr _ (revEdge _).isLt _ (revEdge _).isLt

lemma twice {q : RankOrder} (h : Consecutive q) : opposite (opposite q) = q := by
  apply Array.ext ((op_size _).trans h.size.symm)
  intro i hi hj
  have he : i < 10 := hj.trans_eq h.size
  rw [← getElem!_pos (opposite (opposite q)) i hi,← getElem!_pos q i hj,op_get _ ⟨i,he⟩,op_get,rev_rev]

lemma lex {q r : RankOrder} (hne : ∃ i < 10, q[i]! ≠ r[i]!) :
    lexSmaller q r = true ∨ lexSmaller r q = true := by
  have eq : (fun i : ℕ => r[i]! != q[i]!) = (fun i : ℕ => q[i]! != r[i]!) :=
    funext fun _ => bne_comm
  unfold lexSmaller
  rw [eq]
  cases e : (List.range 10).find? (fun i => q[i]! != r[i]!) with
  | none =>
    obtain ⟨i,hi,hd⟩ := hne
    exact (List.find?_eq_none.mp e i (List.mem_range.mpr hi) (by simpa using hd)).elim
  | some i =>
    have hn : q[i]! ≠ r[i]! := by simpa using List.find?_some e
    simpa using lt_or_gt_of_ne hn

lemma edge_bounds {a b : ℕ} (h : (a,b) ∈ edges) : a < b ∧ b < 5 := by
  simp [edges,vertices] at h
  grind

lemma extremes (i j : Vertex) (h : j < i) :
    let rest := vertices.filter fun k => k != i.val && k != j.val
    ∃ lo hi : Vertex, lo.val = rest[0]! ∧ hi.val = rest[2]! ∧
      lo ≠ i ∧ lo ≠ j ∧ hi ≠ i ∧ hi ≠ j ∧
      ∀ k, k ≠ i → k ≠ j → lo ≤ k ∧ k ≤ hi := by
  revert i j
  decide

lemma comparisons {X : Config} {q : RankOrder} (hr : RealizesRanks X (rank q))
    (ho : OrderedEdgeComparisons X) : orderedComparisons q = true := by
  apply List.all_eq_true.mpr
  rintro ⟨a,b⟩ he
  obtain ⟨hab,hb⟩ := edge_bounds he
  let i : Vertex := ⟨b,hb⟩
  let j : Vertex := ⟨a,hab.trans hb⟩
  obtain ⟨l,u,el,eu,hli,hlj,hui,huj,h⟩ := extremes i j hab
  obtain ⟨hl,hu⟩ := ho i j l u hab hli hlj hui huj h
  have eq := And.intro ((hr _ _ _ _ hlj.symm hli.symm).1.mpr hl)
    ((hr _ _ _ _ hui.symm huj.symm).1.mpr hu)
  unfold rank at eq
  rw [el,eu] at eq
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact eq

/-- Move the center to the front, leaving the other labels in order. -/
def front (c t : Vertex) : Vertex := if t = 0 then c else if t ≤ c then t-1 else t

lemma neighbors (c : Vertex) :
    ∃ π : Perm Vertex, π 0 = c ∧
      vertices.filter (· != c.val) = [(π 1).val,(π 2).val,(π 3).val,(π 4).val] := by
  have h : Function.Injective (front c) :=
    (by decide : ∀ a i j : Vertex, front a i = front a j → i = j) c
  let π := Equiv.ofBijective (front c) (Finite.injective_iff_bijective.mp h)
  refine ⟨π,rfl,?_⟩
  exact (by decide : ∀ a : Vertex, vertices.filter (· != a.val) =
    [(front a 1).val,(front a 2).val,(front a 3).val,(front a 4).val]) c

lemma four (r : ℕ → ℕ) (a b c d : ℕ)
    (h : [a,b,c,d].all (fun i =>
      ([a,b,c,d].countP (fun j => r i == r j)) % 2 == 0) = true) :
    (r a = r b ∧ r c = r d) ∨ (r a = r c ∧ r b = r d) ∨ (r a = r d ∧ r b = r c) := by
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,beq_iff_eq,List.countP_cons,
    List.countP_nil] at h
  grind

def NoPairs (q : RankOrder) : Prop :=
  ∀ π : Perm Vertex, rank q (π 0) (π 1) = rank q (π 0) (π 2) →
    rank q (π 0) (π 3) ≠ rank q (π 0) (π 4)

lemma odd {q : RankOrder} (no : NoPairs q) : evenNeighborPairs q = false := by
  apply List.any_eq_false.mpr
  intro c hc
  have hc' : c < 5 := List.mem_range.mp hc
  obtain ⟨π,hπ,he⟩ := neighbors ⟨c,hc'⟩
  intro h
  dsimp only at h
  rw [show vertices.filter (· != c) = _ from he] at h
  have h0 : (π 0).val = c := congrArg Fin.val hπ
  rw [← h0] at h
  rcases four (fun i => q[edge (π 0) i]!) _ _ _ _ h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact no π a b
  · exact no ((swap 2 3).trans π) a b
  · exact no ((swap 2 4).trans π) a b.symm

def exterior (a b c : Vertex) (i : ℕ) : Vertex := ⟨(exteriors a b c)[i]! % 5,by omega⟩

lemma arrange (a b c : Vertex) (hab : a < b) (ha : a ≠ c) (hb : b ≠ c) :
    ∃ π : Perm Vertex, π 0 = c ∧ π 1 = a ∧ π 2 = b ∧
      (π 3).val = (exteriors a b c)[0]! ∧ (π 4).val = (exteriors a b c)[1]! := by
  have tab : ∀ x y z : Vertex, x < y → x ≠ z → y ≠ z →
      (exterior x y z 0).val = (exteriors x y z)[0]! ∧
      (exterior x y z 1).val = (exteriors x y z)[1]! ∧
      ∀ i j : Vertex, ![z,x,y,exterior x y z 0,exterior x y z 1] i =
        ![z,x,y,exterior x y z 0,exterior x y z 1] j → i = j := by decide
  obtain ⟨hi,hj,h⟩ := tab a b c hab ha hb
  let v : Vertex → Vertex := ![c,a,b,exterior a b c 0,exterior a b c 1]
  have hv : Function.Injective v := fun _ _ => h _ _
  exact ⟨Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv),rfl,rfl,rfl,hi,hj⟩

/-- Arithmetic content of the second Boolean filter, written with
the same half-open intervals as the geometric statement. -/
def Pass (ai bi aj bj ic jc : ℕ) : Prop :=
  ((ai < bi ∧ bj < aj) ∨ (bi < ai ∧ aj < bj)) ∧ ic ≠ jc ∧
  (ic < jc → ¬ Set.Ioc (min ai bi) (max ai bi) ⊆ Set.Ioc (min aj bj) (max aj bj)) ∧
  (jc < ic → ¬ Set.Ioc (min aj bj) (max aj bj) ⊆ Set.Ioc (min ai bi) (max ai bi))

lemma Pass.ok {ai bi aj bj ic jc : ℕ} (hp : Pass ai bi aj bj ic jc) :
    let I := min aj bj <= min ai bi && max ai bi <= max aj bj
    let J := min ai bi <= min aj bj && max aj bj <= max ai bi
    let signs := (ai < bi && bj < aj) || (bi < ai && aj < bj)
    ¬ (!signs || (ic < jc && I) || (jc < ic && J) || (ic == jc && I != J)) = true := by
  obtain ⟨hs,hne,hi,hj⟩ := hp
  have i (h : ic < jc) (h₁ : min aj bj ≤ min ai bi) (h₂ : max ai bi ≤ max aj bj) : False :=
    hi h fun _ hx => ⟨h₁.trans_lt hx.1,hx.2.trans h₂⟩
  have j (h : jc < ic) (h₁ : min ai bi ≤ min aj bj) (h₂ : max aj bj ≤ max ai bi) : False :=
    hj h fun _ hx => ⟨h₁.trans_lt hx.1,hx.2.trans h₂⟩
  simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,
    decide_eq_true_eq, beq_iff_eq]
  grind

def Singles (q : RankOrder) : Prop :=
  ∀ (π : Perm Vertex), rank q (π 0) (π 1) = rank q (π 0) (π 2) →
    Pass (rank q (π 1) (π 3)) (rank q (π 2) (π 3)) (rank q (π 1) (π 4))
      (rank q (π 2) (π 4)) (rank q (π 3) (π 0)) (rank q (π 4) (π 0))

lemma possible {q : RankOrder} (single : Singles q) : impossibleNeighborPair q = false := by
  apply List.any_eq_false.mpr
  intro c hc
  apply Bool.eq_false_iff.mp
  apply List.any_eq_false.mpr
  rintro ⟨a,b⟩ he
  have hc' : c < 5 := List.mem_range.mp hc
  obtain ⟨hab,hb⟩ := edge_bounds he
  have ha := hab.trans hb
  dsimp only
  split
  · simp
  next h =>
    have h₁ : a ≠ c := by intro e; simp [e] at h
    have h₂ : b ≠ c := by intro e; simp [e] at h
    have e : q[edge c a]! = q[edge c b]! := by
      by_contra hn
      simp [hn] at h
    obtain ⟨π,h₀,h₁',h₂',hi,hj⟩ := arrange ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc'⟩ hab
      (fun t => h₁ (congrArg Fin.val t)) (fun t => h₂ (congrArg Fin.val t))
    have t := single π (by rw [h₀,h₁',h₂']; exact e)
    unfold rank at t
    rw [h₀,h₁',h₂',hi,hj] at t
    exact t.ok

variable {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config} {q : RankOrder}

lemma relabel (hm : OutsideMinimum f X) (π : Perm Vertex) : OutsideMinimum f (X ∘ π) := by
  have hc : Congruent X (X ∘ π) :=
    ⟨1,π.symm,by simp,fun i => by simp⟩
  refine ⟨⟨Foundation.f1.congruentValid _ _ hc hm.1.1,?_⟩,?_⟩
  · intro Y hY
    rw [← Foundation.f1.congruentEnergy f _ _ hc]
    exact hm.1.2 Y hY
  · rintro ⟨a,b,hd,h⟩
    exact hm.2 ⟨a,b,hd,MirrorClass.trans hc h⟩

/-- If reversal fixed all ten ranks, it would preserve every inner
product, including the diagonal. -/
lemma orientation (hf : SeriesData f c) (hp : PositiveAtLeast 7 c) (hm : OutsideMinimum f X)
    (hr : Realizes X q) : ∃ e < 10, q[e]! ≠ (opposite q)[e]! := by
  by_contra! he
  have invariant (e : Fin 10) : edgeInner X (revEdge e) = edgeInner X e := by
    have eq := (he e e.isLt).trans (op_get q e)
    exact le_antisymm
      (le_of_not_gt fun h => eq.not_lt ((hr _ e.isLt _ (revEdge e).isLt).mp h))
      (le_of_not_gt fun h => eq.symm.not_lt ((hr _ (revEdge e).isLt _ e.isLt).mp h))
  have h := g12.trivialGramAutomorphisms f c X Fin.revPerm hf hp hm (by
    intro i j
    by_cases hij : i = j
    · subst j
      exact (hm.1.1.1 _).trans (hm.1.1.1 _).symm
    · let e : Fin 10 := ⟨edge i j,edge_ok i j hij⟩
      exact (edge_ip (fun k => X k.rev) i j hij).symm.trans ((op_ip X e).trans
        ((invariant e).trans (edge_ip X i j hij))))
  exact (by decide : (0 : Vertex).rev ≠ 0) (DFunLike.congr_fun h 0)

lemma filters (hf : SeriesData f c) (hp : PositiveAtLeast 7 c) (hm : OutsideMinimum f X)
    (hr : Realizes X q) : NoPairs q ∧ Singles q := by
  have hp' : PositiveAtLeast 2 c := by obtain ⟨n,hn,h⟩ := hp; exact ⟨n,by omega,h⟩
  obtain ⟨hs,hb⟩ := Bisect.stationary (Foundation.f2.strictness _ _ hf hp') hm
  have r := ranks hr
  constructor
  · intro π h₁ h₂
    have ne {i j : Vertex} (h : i ≠ j) := π.injective.ne h
    exact g12.twoPairs f c X π hf hp hm hs hb
      ((r _ _ _ _ (ne (by decide)) (ne (by decide))).2.mp h₁)
      ((r _ _ _ _ (ne (by decide)) (ne (by decide))).2.mp h₂)
  · intro π h
    have ne {i j : Vertex} (h : i ≠ j) := π.injective.ne h
    have he : ip X (π 0) (π 1) = ip X (π 0) (π 2) :=
      (r _ _ _ _ (ne (by decide)) (ne (by decide))).2.mp h
    obtain ⟨_,hsign,hi,hj,_⟩ := g12.equalNeighbor f c X (rank q) π hf hp hm hs hb r he
    refine ⟨?_,?_,hi,hj⟩
    · rcases mul_neg_iff.mp hsign with ⟨a,b⟩ | ⟨a,b⟩
      · exact Or.inr ⟨(r _ _ _ _ (ne (by decide)) (ne (by decide))).1.mpr (sub_pos.mp a),
          (r _ _ _ _ (ne (by decide)) (ne (by decide))).1.mpr (sub_neg.mp b)⟩
      · exact Or.inl ⟨(r _ _ _ _ (ne (by decide)) (ne (by decide))).1.mpr (sub_neg.mp a),
          (r _ _ _ _ (ne (by decide)) (ne (by decide))).1.mpr (sub_pos.mp b)⟩
    · intro e
      have eq : ip X (π 3) (π 0) = ip X (π 4) (π 0) :=
        (r _ _ _ _ (ne (by decide)) (ne (by decide))).2.mp e
      rw [Neighbors.sym X (π 3),Neighbors.sym X (π 4)] at eq
      exact g12.twoPairs f c X π hf hp hm hs hb he eq

/-- Whichever direction wins the lexicographic comparison, the
certificate may still request either orientation of the actual points. -/
theorem both (hf : SeriesData f c) (hp : PositiveAtLeast 7 c) (hm : OutsideMinimum f X)
    (d : OrderedGaleData f X) (h : Consecutive q) (hr : Realizes X q)
    (hl : lexSmaller q (opposite q) = true) :
    eligible q = true ∧ ∀ b : Bool, let Y := orientedConfig X b
      Realizes Y (oriented ⟨q,b⟩) ∧ OutsideMinimum f Y ∧ Nonempty (OrderedGaleData f Y) := by
  obtain ⟨hn,hs⟩ := filters hf hp hm hr
  constructor
  · simp [eligible,h.valid,comparisons (ranks hr) d.edgeOrder,odd hn,possible hs,hl]
  · intro b
    cases b
    · exact ⟨hr,hm,⟨d⟩⟩
    · exact ⟨(reverse h hr).2,relabel hm Fin.revPerm,g12.reversal _ _ d⟩

end Rank

open Rank in
theorem b03 : GeometricAdmissibility := by
  rintro f X ⟨hx,hn,c,hc,ht,hp⟩
  have hf : SeriesData f c := ⟨ht,hc⟩
  have hm : OutsideMinimum f X := ⟨hx,hn⟩
  obtain ⟨π,⟨d⟩⟩ := g10 f c X hf hp hm
  have hy := relabel hm π
  obtain ⟨q,h,hr⟩ := compress (X ∘ π)
  rcases lex (orientation hf hp hy hr) with hl | hl
  · exact ⟨π,q,both hf hp hy d h hr hl⟩
  · obtain ⟨h',hr'⟩ := reverse h hr
    obtain ⟨d'⟩ := g12.reversal _ _ d
    refine ⟨Fin.revPerm.trans π,opposite q,both hf hp (relabel hy Fin.revPerm) d' h' hr' ?_⟩
    rwa [twice h]

end
end FivePointMonotone.Solutions.Orders
