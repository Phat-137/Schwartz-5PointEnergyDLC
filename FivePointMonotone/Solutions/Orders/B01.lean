import FivePointMonotone.TaskStatements.Orders
import Mathlib.Data.List.Sublists

namespace FivePointMonotone.Solutions.Orders

open OrderCertificate

namespace Enumeration

/-- Two comparisons for each pair, in precisely the orientation of the checker. -/
def rules : List (ℕ × ℕ) := edges.flatMap fun (j,i) =>
  let rest := vertices.filter fun k => k != i && k != j
  let low := rest[0]!
  let high := rest[2]!
  [(edge j low,edge i low),(edge i high,edge j high)]

lemma compares (q : RankOrder) :
    orderedComparisons q = true ↔ ∀ a b, (a,b) ∈ rules → q[a]! < q[b]! := by
  have h : (∀ a b, (a,b) ∈ rules → q[a]! < q[b]!) ↔
      rules.all (fun (a,b) => q[a]! < q[b]!) = true := by
    simp [List.all_eq_true]
  rw [h]
  simp [rules,orderedComparisons,List.all_flatMap]

lemma endpoints {a b : ℕ} (h : (a,b) ∈ rules) : a < 10 ∧ b < 10 := by
  have t : rules.all (fun (i,j) => i < 10 && j < 10) = true := by decide
  simpa using List.all_eq_true.mp t _ h

/-- An absent level would leave the running mask unchanged between two pushes. -/
private def fill (q : RankOrder) (n c : ℕ) : ℕ :=
  (List.range 10).foldl (fun b e => if q[e]! = n then b ||| (1 <<< e) else b) c

private def mask (q : RankOrder) : ℕ → ℕ
  | 0 => 0
  | n+1 => fill q n (mask q n)

private lemma masks (q : RankOrder) :
    chain q = ((List.range (q.foldl max 0 + 2)).map (mask q)).toArray := by
  have branch (p : Prop) [Decidable p] (a b : ℕ) :
      (if p then (pure (ForInStep.yield a) : Id (ForInStep ℕ)) else pure (ForInStep.yield b)) =
        pure (ForInStep.yield (if p then a else b)) := by split <;> rfl
  have iter (n : ℕ) :
      (List.range n).foldl (fun z : Array ℕ × ℕ => fun a =>
        let c := fill q a z.2
        (z.1.push c,c)) (#[0],0) = (((List.range (n+1)).map (mask q)).toArray,mask q n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,ih,List.range_succ (n := n+1)]
      simp [mask]
  have h := congrArg Prod.fst (iter (q.foldl max 0 + 1))
  simpa [chain,branch,← List.range_eq_range',List.idRun_foldlM,fill] using h

theorem no_gaps {q : RankOrder} (hq : validRank q = true) {n i : ℕ}
    (hi : i < 10) (hn : n ≤ q[i]!) : ∃ j < 10, q[j]! = n := by
  simp only [validRank,sortedMasks,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    List.mem_range,decide_eq_true_eq] at hq
  have hs := hq.1.1
  have ne : q ≠ #[] := by intro e; simp [e] at hs
  have hm : n ≤ q.foldl max 0 := by
    apply hn.trans
    rw [getElem!_pos q i (by omega),Array.foldl_max_eq_max ne]
    exact (Array.le_max_of_mem (Array.getElem_mem _)).trans (le_max_right _ _)
  have st := hq.2.1.1 n (by rw [masks]; simp; omega)
  rw [masks] at st
  have hst : mask q n < mask q (n+1) := by
    simpa [show n < q.foldl max 0 + 2 by omega,
      show n+1 < q.foldl max 0 + 2 by omega] using st
  by_contra h
  have idle (l : List ℕ) (hl : ∀ j ∈ l, j < 10) (m : ℕ) :
      l.foldl (fun b e => if q[e]! = n then b ||| (1 <<< e) else b) m = m := by
    induction l with
    | nil => rfl
    | cons j t ih =>
      have miss : q[j]! ≠ n := fun e => h ⟨j,hl j (by simp),e⟩
      rw [List.foldl_cons,ite_eq_right miss,ih (fun k hk => hl k (by simp [hk]))]
  rw [mask,fill,idle _ (fun _ hj => List.mem_range.mp hj)] at hst
  exact lt_irrefl _ hst

/-- Remaining edges with no remaining predecessor. -/
def free (r : List ℕ) := r.filter fun b =>
  rules.all fun (a,c) => c != b || !r.contains a

def layers (r : List ℕ) := (free r).sublists.filter (· != [])

def dropLayer (r l : List ℕ) := r.filter fun i => !l.contains i

def assign (p : RankOrder) (n : ℕ) (l : List ℕ) : RankOrder :=
  Array.ofFn fun i : Fin 10 => if l.contains i.val then n else p[i.val]!

def generate : ℕ → ℕ → List ℕ → RankOrder → List RankOrder
  | 0, _, r, p => if r = [] then [p] else []
  | k+1, n, r, p => if r = [] then [p] else
    (layers r).flatMap fun l => generate k (n+1) (dropLayer r l) (assign p n l)

def raw := generate 10 0 (List.range 10) (Array.replicate 10 0)

def canonical := (raw.filter eligible).mergeSort lexSmaller

lemma free_iff {b : ℕ} {r : List ℕ} :
    b ∈ free r ↔ b ∈ r ∧ ∀ a, (a,b) ∈ rules → a ∉ r := by
  simp [free,List.all_eq_true]
  grind

lemma dropped {i : ℕ} {r l : List ℕ} :
    i ∈ dropLayer r l ↔ i ∈ r ∧ i ∉ l := by simp [dropLayer]

lemma assigned (p : RankOrder) (n : ℕ) (l : List ℕ) {i : ℕ} (hi : i < 10) :
    (assign p n l)[i]! = if i ∈ l then n else p[i]! := by simp [assign,hi]

private lemma complete {q : RankOrder} (hq : validRank q = true)
    (ho : orderedComparisons q = true) (k n : ℕ) (r : List ℕ) (p : RankOrder)
    (hk : k+n = 10) (hr : ∀ i, i ∈ r ↔ i < 10 ∧ n ≤ q[i]!)
    (hp : p.size = 10) (fixed : ∀ i < 10, q[i]! < n → p[i]! = q[i]!) :
    q ∈ generate k n r p := by
  have hv := hq
  simp only [validRank,Bool.and_eq_true,beq_iff_eq,Array.all_eq_true,decide_eq_true_eq] at hv
  have hs := hv.1.1
  have finish (j n : ℕ) (r : List ℕ) (p : RankOrder)
      (hr : ∀ i, i ∈ r ↔ i < 10 ∧ n ≤ q[i]!) (hp : p.size = 10)
      (fixed : ∀ i < 10, q[i]! < n → p[i]! = q[i]!) (he : r = []) :
      q ∈ generate j n r p := by
    have eq : p = q := by
      apply Array.ext (by omega)
      intro i hi hj
      have lt : q[i]! < n := by
        by_contra! h
        exact List.not_mem_nil ((he ▸ (hr i).mpr ⟨by omega,h⟩) : i ∈ [])
      simpa only [getElem!_pos p i hi,getElem!_pos q i hj] using fixed i (by omega) lt
    subst r
    cases j <;> simp [generate,eq]
  induction k generalizing n r p with
  | zero =>
    apply finish _ n r p hr hp fixed
    by_contra he
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ he
    obtain ⟨ix,inx⟩ := (hr i).mp hi
    have bound := hv.1.2 i (by omega)
    rw [← getElem!_pos q i (by omega)] at bound
    omega
  | succ k ih =>
    by_cases he : r = []
    · exact finish _ n r p hr hp fixed he
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ he
    obtain ⟨ix,inx⟩ := (hr i).mp hi
    let l := (free r).filter fun j => q[j]! == n
    have hl (j : ℕ) : j ∈ l ↔ j < 10 ∧ q[j]! = n := by
      simp only [l,List.mem_filter,free_iff,beq_iff_eq,hr]
      refine ⟨fun h => ⟨h.1.1.1,h.2⟩,fun ⟨hj,ej⟩ => ⟨⟨⟨hj,ej.ge⟩,?_⟩,ej⟩⟩
      intro a ha h
      have hlt := (compares q).mp ho a j ha
      omega
    have hl' : l ∈ layers r := by
      obtain ⟨j,hj,eq⟩ := no_gaps hq ix inx
      have h := (hl j).mpr ⟨hj,eq⟩
      exact List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist,
        by simp [show l ≠ [] from fun e => by simp [e] at h]⟩
    rw [generate,ite_eq_right he,List.mem_flatMap]
    refine ⟨l,hl',?_⟩
    apply ih _ _ _ (by omega)
    · intro j
      rw [dropped,hr,hl]
      omega
    · simp [assign]
    · intro j hj lt
      simp only [assigned _ _ _ hj,hl]
      split
      · omega
      · exact fixed j hj (by omega)

theorem mem_raw {q : RankOrder} (hv : validRank q = true)
    (ho : orderedComparisons q = true) : q ∈ raw :=
  complete hv ho 10 0 _ _ rfl (by simp) (by simp) (by simp)

/-- The branch preserves all old labels, uses only fresh labels on the
remaining edges, and respects every comparison between those edges. -/
private structure Output (n : ℕ) (r : List ℕ) (p q : RankOrder) : Prop where
  fixed : ∀ i < 10, i ∉ r → q[i]! = p[i]!
  lower : ∀ i ∈ r, n ≤ q[i]!
  strict : ∀ a ∈ r, ∀ b ∈ r, (a,b) ∈ rules → q[a]! < q[b]!

private lemma output {k n : ℕ} {r : List ℕ} {p q : RankOrder}
    (hr : ∀ i ∈ r, i < 10) (h : q ∈ generate k n r p) : Output n r p q := by
  induction k generalizing n r p with
  | zero =>
    simp [generate] at h
    obtain ⟨rfl,rfl⟩ := h
    constructor <;> simp
  | succ k ih =>
    by_cases he : r = []
    · simp [generate,he] at h
      subst q
      subst r
      constructor <;> simp
    rw [generate,ite_eq_right he,List.mem_flatMap] at h
    obtain ⟨l,hl,hq⟩ := h
    have sub := (List.mem_sublists.mp (List.mem_filter.mp hl).1).subset
    have t := ih (fun i hi => hr i (dropped.mp hi).1) hq
    have set (i : ℕ) (hi : i ∈ l) : q[i]! = n := by
      have lt := hr i (free_iff.mp (sub hi)).1
      rw [t.fixed i lt (by simp [dropped,hi]),assigned _ _ _ lt,ite_eq_left hi]
    constructor
    · intro i hi ho
      have no : i ∉ l := fun m => ho (free_iff.mp (sub m)).1
      rw [t.fixed i hi (by simp [dropped,ho]),assigned _ _ _ hi,ite_eq_right no]
    · intro i hi
      by_cases m : i ∈ l
      · exact (set i m).ge
      · exact Nat.le_of_succ_le (t.lower i (dropped.mpr ⟨hi,m⟩))
    · intro a ha b hb hab
      have nb : b ∉ l := fun m => (free_iff.mp (sub m)).2 a hab ha
      have mb := dropped.mpr ⟨hb,nb⟩
      by_cases ma : a ∈ l
      · rw [set a ma]
        exact t.lower b mb
      · exact t.strict a (dropped.mpr ⟨ha,ma⟩) b mb hab

theorem ordered {q : RankOrder} (h : q ∈ raw) : orderedComparisons q = true := by
  apply (compares q).mpr
  intro a b hab
  have t := output (r := List.range 10) (fun _ hi => List.mem_range.mp hi) h
  exact t.strict a (List.mem_range.mpr (endpoints hab).1)
    b (List.mem_range.mpr (endpoints hab).2) hab

/-- A sublist of a list without repetitions is determined by its members. -/
private lemma recover {l r : List ℕ} (hs : l.Sublist r) (hr : r.Nodup)
    (f : ℕ → Bool) (hf : ∀ i ∈ r, f i = true ↔ i ∈ l) : r.filter f = l := by
  induction hs with
  | slnil => rfl
  | @cons l r a h ih =>
    have no : a ∉ l := fun m => (List.nodup_cons.mp hr).1 (h.subset m)
    have neg : f a = false := by simpa [no] using hf a (by simp)
    rw [List.filter_cons_of_neg (by simp [neg])]
    exact ih (List.nodup_cons.mp hr).2 (fun i hi => hf i (by simp [hi]))
  | @cons_cons l r a h ih =>
    rw [List.filter_cons_of_pos ((hf a (by simp)).mpr (by simp))]
    congr 1
    apply ih (List.nodup_cons.mp hr).2
    intro i hi
    have hn : i ≠ a := fun e => (List.nodup_cons.mp hr).1 (e ▸ hi)
    simpa [hn] using hf i (by simp [hi])

/-- The fibre of the next label recovers the branch, so distinct branches
have disjoint outputs. No duplicate removal or hash table is needed. -/
private lemma branch {k n : ℕ} {r l : List ℕ} {p q : RankOrder}
    (hr : ∀ i ∈ r, i < 10) (hd : r.Nodup) (hl : l ∈ layers r)
    (hq : q ∈ generate k (n+1) (dropLayer r l) (assign p n l)) :
    r.filter (fun i => q[i]! == n) = l := by
  have hs : l.Sublist r :=
    (List.mem_sublists.mp (List.mem_filter.mp hl).1).trans List.filter_sublist
  have t := output (fun i hi => hr i (dropped.mp hi).1) hq
  apply recover hs hd
  intro i hi
  have lt := hr i hi
  by_cases m : i ∈ l
  · simp [t.fixed i lt (by simp [dropped,m]),assigned _ _ _ lt,m]
  · have bound := t.lower i (dropped.mpr ⟨hi,m⟩)
    simp [m,show q[i]! ≠ n by omega]

private lemma unique (k n : ℕ) (r : List ℕ) (p : RankOrder)
    (hr : ∀ i ∈ r, i < 10) (hd : r.Nodup) : (generate k n r p).Nodup := by
  induction k generalizing n r p with
  | zero => rw [generate]; split <;> simp
  | succ k ih =>
    rw [generate]
    split
    · simp
    refine List.nodup_flatMap.mpr ⟨fun l _ => ih _ _ _
      (fun i hi => hr i (dropped.mp hi).1) (hd.filter _),?_⟩
    have nd : (layers r).Nodup := (hd.filter _).sublists.filter _
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb ne q hqa hqb
    exact ne ((branch hr hd ha hqa).symm.trans (branch hr hd hb hqb))

/-- A small certificate for the size *before* the neighbour tests.
Each entry gives the number of continuations from one remaining set. -/
private def table : List (List ℕ × ℕ) :=
  [([],1), ([3],1), ([4],1), ([5],1), ([7],1), ([2,3],1), ([3,4],3), ([3,5],3), ([3,6],1),
   ([3,7],3), ([4,5],3), ([4,7],3), ([5,7],3), ([2,3,4],5), ([2,3,5],5), ([2,3,6],3),
   ([2,3,7],5), ([3,4,5],13), ([3,4,6],5), ([3,4,7],13), ([3,5,6],5), ([3,5,7],13), ([3,6,7],5),
   ([4,5,7],13), ([1,2,3,4],5), ([2,3,4,5],31), ([2,3,4,6],19), ([2,3,4,7],31), ([2,3,5,6],19),
   ([2,3,5,7],31), ([2,3,6,7],19), ([3,4,5,6],31), ([3,4,5,7],75), ([3,4,6,7],31),
   ([3,5,6,7],31), ([3,6,7,8],5), ([1,2,3,4,5],41), ([1,2,3,4,6],29), ([1,2,3,4,7],41),
   ([2,3,4,5,6],145), ([2,3,4,5,7],233), ([2,3,4,6,7],145), ([2,3,5,6,7],145), ([2,3,6,7,8],29),
   ([3,4,5,6,7],233), ([3,4,6,7,8],41), ([3,5,6,7,8],41), ([1,2,3,4,5,6],275),
   ([1,2,3,4,5,7],387), ([1,2,3,4,6,7],275), ([2,3,4,5,6,7],1303), ([2,3,4,6,7,8],275),
   ([2,3,5,6,7,8],275), ([3,4,5,6,7,8],387), ([0,1,2,3,4,5,6],275), ([1,2,3,4,5,6,7],2965),
   ([1,2,3,4,6,7,8],695), ([2,3,4,5,6,7,8],2965), ([2,3,5,6,7,8,9],275),
   ([0,1,2,3,4,5,6,7],3515), ([1,2,3,4,5,6,7,8],8623), ([2,3,4,5,6,7,8,9],3515),
   ([0,1,2,3,4,5,6,7,8],15103), ([1,2,3,4,5,6,7,8,9],15103), ([0,1,2,3,4,5,6,7,8,9],38829)]

private def recurrence (t : List (List ℕ × ℕ)) : Bool :=
  t.all fun (r,v) =>
    if r = [] then v == 1 else
      let next := (layers r).map (dropLayer r)
      next.all (fun s => s.length < r.length && (t.lookup s).isSome) &&
        ((next.map fun s => (t.lookup s).getD 0).sum == v)

private lemma count {t : List (List ℕ × ℕ)} (ht : recurrence t = true)
    (k n : ℕ) (p : RankOrder) (r : List ℕ) (v : ℕ) (hr : r.length ≤ k)
    (hv : t.lookup r = some v) : (generate k n r p).length = v := by
  have checked (r : List ℕ) (v : ℕ) (hv : t.lookup r = some v) :
      (if r = [] then v == 1 else
        let next := (layers r).map (dropLayer r)
        next.all (fun s => s.length < r.length && (t.lookup s).isSome) &&
          ((next.map fun s => (t.lookup s).getD 0).sum == v)) = true := by
    have mem : (r,v) ∈ t := by
      obtain ⟨a,b,e,_⟩ := List.lookup_eq_some_iff.mp hv
      simp [e]
    exact List.all_eq_true.mp ht _ mem
  induction k generalizing r v n p with
  | zero =>
    have he : r = [] := by simpa using hr
    subst r
    have ev : v = 1 := by simpa using checked [] v hv
    simp [generate,ev]
  | succ k ih =>
    have h := checked r v hv
    by_cases he : r = []
    · subst r
      have ev : v = 1 := by simpa using h
      simp [generate,ev]
    simp only [he,↓reduceIte,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
      decide_eq_true_eq] at h
    rw [generate,ite_eq_right he,List.length_flatMap,h.2.symm]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro l hl
    obtain ⟨lt,is⟩ := h.1 _ (List.mem_map_of_mem hl)
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp is
    simp only [Function.comp_apply,hw,Option.getD_some]
    apply ih _ _ _ _ (by omega) hw

set_option maxHeartbeats 1500000 in
theorem raw_length : raw.length = 38829 := by
  have check : recurrence table = true := by decide +kernel
  exact count check 10 0 (Array.replicate 10 0) (List.range 10) 38829 (by decide) (by decide +kernel)

theorem raw_nodup : raw.Nodup := unique 10 0 _ _
  (fun _ hi => List.mem_range.mp hi) List.nodup_range

theorem nodup : canonical.Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (raw_nodup.filter _)

theorem exact_keys (q : RankOrder) : eligible q = true ↔ q ∈ canonical := by
  rw [canonical,List.mem_mergeSort,List.mem_filter]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  simp only [eligible,Bool.and_eq_true] at h
  exact mem_raw h.1.1.1.1 h.1.1.1.2

end Enumeration

/-- No order convention is required of the file. In particular there is
no assumption that its entries are eligible, exhaustive, or distinct. -/
theorem b01_iff : EnumerationComplete ↔
    ∃ qs, decodeIndex candidateText = .ok qs ∧ qs.length = 15850 ∧
      qs.Perm Enumeration.canonical := by
  constructor
  · rintro ⟨qs,hread,hn,hc,h⟩
    refine ⟨qs,hread,hc,(List.perm_ext_iff_of_nodup hn Enumeration.nodup).mpr ?_⟩
    exact fun q => (h q).symm.trans (Enumeration.exact_keys q)
  · rintro ⟨qs,hread,hc,hp⟩
    refine ⟨qs,hread,hp.nodup_iff.mpr Enumeration.nodup,hc,?_⟩
    exact fun q => (Enumeration.exact_keys q).trans hp.mem_iff.symm

/-- Only the finite input check remains. The proof above never reads the file. -/
theorem b01_of (read : decodeIndex candidateText = .ok Enumeration.canonical)
    (count : Enumeration.canonical.length = 15850) : EnumerationComplete :=
  ⟨_,read,Enumeration.nodup,count,Enumeration.exact_keys⟩

end FivePointMonotone.Solutions.Orders
