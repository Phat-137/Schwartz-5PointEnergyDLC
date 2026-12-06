import FivePointMonotone.Solutions.Orders.B01.Enumeration

namespace FivePointMonotone.Solutions.Orders.Enumeration.Bitmap

open OrderCertificate

/-- Bit k of column (i,j) records whether i precedes j in output k.
Only comparisons between remaining edges have to be stored. -/
structure Box where
  len : ℕ
  lt : ℕ → ℕ → ℕ

def mask (n : ℕ) : ℕ := (1 <<< n) - 1

@[simp] lemma mask_bit (n i : ℕ) : (mask n).testBit i = decide (i < n) := by
  simp [mask,Nat.one_shiftLeft]

def empty : Box := ⟨0,fun _ _ => 0⟩
def one : Box := ⟨1,fun _ _ => 0⟩

def join (a b : Box) : Box := ⟨a.len + b.len,fun i j =>
  (a.lt i j &&& mask a.len) ||| (b.lt i j <<< a.len)⟩

def put (l : List ℕ) (b : Box) : Box := ⟨b.len,fun i j =>
  if j ∈ l then 0 else if i ∈ l then mask b.len else b.lt i j⟩

def node (r : List ℕ) (get : List ℕ → Box) : Box :=
  if r = [] then one else
    ((layers r).map fun l => put l (get (dropLayer r l))).foldr join empty

structure Represents (r : List ℕ) (xs : List RankOrder) (b : Box) : Prop where
  len : b.len = xs.length
  lt : ∀ k (hk : k < xs.length), ∀ i ∈ r, ∀ j ∈ r,
    (b.lt i j).testBit k = decide (xs[k][i]! < xs[k][j]!)

lemma Represents.append {r : List ℕ} {xs ys : List RankOrder} {a b : Box}
    (ha : Represents r xs a) (hb : Represents r ys b) :
    Represents r (xs ++ ys) (join a b) := by
  constructor
  · simp [join,ha.len,hb.len]
  intro k hk i hi j hj
  simp only [join,Nat.testBit_or,Nat.testBit_and,mask_bit,Nat.testBit_shiftLeft,ha.len]
  by_cases lt : k < xs.length
  · rw [List.getElem_append_left lt]
    simp [lt,not_le.mpr lt,ha.lt k lt i hi j hj]
  · have ge := le_of_not_gt lt
    rw [List.getElem_append_right ge]
    have k' : k - xs.length < ys.length := by simp at hk; omega
    simp [lt,ge,hb.lt _ k' i hi j hj]

lemma Represents.concat {r : List ℕ} (ls : List (List ℕ))
    (F : List ℕ → List RankOrder) (B : List ℕ → Box)
    (h : ∀ l ∈ ls, Represents r (F l) (B l)) :
    Represents r (ls.flatMap F) ((ls.map B).foldr join empty) := by
  induction ls with
  | nil => exact ⟨rfl,by simp⟩
  | cons l ls ih =>
    rw [List.flatMap_cons,List.map_cons,List.foldr_cons]
    exact (h l (by simp)).append (ih (fun s hs => h s (by simp [hs])))

/-- In one branch, a comparison is already settled as soon as either
of the edges is in the new layer. Otherwise the suffix supplies the bit. -/
lemma Represents.layer {r l : List ℕ} {k n : ℕ} {p : RankOrder} {b : Box}
    (hr : ∀ i ∈ r, i < 10)
    (h : Represents (dropLayer r l) (generate k (n+1) (dropLayer r l) (assign p n l)) b) :
    Represents r (generate k (n+1) (dropLayer r l) (assign p n l)) (put l b) := by
  refine ⟨h.len,?_⟩
  intro z hz i hi j hj
  have t := output (k := k) (n := n+1) (r := dropLayer r l) (p := assign p n l)
    (fun e he => hr e (dropped.mp he).1) (List.getElem_mem hz)
  have placed (e : ℕ) (he : e ∈ r) (m : e ∈ l) :
      (generate k (n+1) (dropLayer r l) (assign p n l))[z][e]! = n := by
    rw [t.fixed e (hr e he) (by simp [dropped,m]),assigned _ _ _ (hr e he),ite_eq_left m]
  by_cases mj : j ∈ l
  · have hle : n ≤ (generate k (n+1) (dropLayer r l) (assign p n l))[z][i]! := by
      by_cases mi : i ∈ l
      · exact (placed i hi mi).ge
      · exact Nat.le_of_succ_le (t.lower i (dropped.mpr ⟨hi,mi⟩))
    simp [put,mj,placed j hj mj,not_lt.mpr hle]
  · have dj := dropped.mpr ⟨hj,mj⟩
    by_cases mi : i ∈ l
    · have lt : n < (generate k (n+1) (dropLayer r l) (assign p n l))[z][j]! := t.lower j dj
      simp [put,mj,mi,placed i hi mi,lt,h.len,hz]
    · simpa [put,mj,mi] using h.lt z hz i (dropped.mpr ⟨hi,mi⟩) j dj

/-- A topological ordering of the remaining sets suffices. Reordering or
omitting a required state must fail the closure check. -/
def closed : List (List ℕ) → Bool
  | [] => true
  | r :: rs => closed rs && r.all (· < 10) &&
      (layers r).all fun l =>
        let s := dropLayer r l
        s.length < r.length && rs.contains s

def compile (rs : List (List ℕ)) : List (List ℕ × Box) :=
  rs.foldr (fun r t => (r,node r fun s => (t.lookup s).getD empty) :: t) []

def get (rs : List (List ℕ)) (r : List ℕ) := ((compile rs).lookup r).getD empty

lemma correct {rs : List (List ℕ)} (hc : closed rs = true) {r : List ℕ} (hr : r ∈ rs)
    (k n : ℕ) (p : RankOrder) (hk : r.length ≤ k) :
    Represents r (generate k n r p) (get rs r) := by
  induction rs generalizing r k n p with
  | nil => simp at hr
  | cons u rs ih =>
    simp only [closed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
      List.contains_iff_mem] at hc
    by_cases eq : r = u
    · subst u
      have e : get (r :: rs) r = node r (get rs) := by
        simp [get,compile]
        rfl
      rw [e]
      by_cases he : r = []
      · subst r
        cases k <;> simp [generate,node] <;> exact ⟨rfl,by simp⟩
      cases k with
      | zero => simp_all
      | succ k =>
        rw [generate,ite_eq_right he,node,ite_eq_right he]
        apply Represents.concat
        intro l hl
        have h := hc.2 l hl
        exact (ih hc.1.1 h.2 k (n+1) (assign p n l) (by omega)).layer hc.1.2
    · have e : get (u :: rs) r = get rs r := by
        simp [get,compile,List.lookup_cons,show (r == u) = false by simpa using eq]
      rw [e]
      exact ih hc.1.1 (by simpa [eq] using hr) k n p hk

def states : List (List ℕ) :=
  [[0,1,2,3,4,5,6,7,8,9], [1,2,3,4,5,6,7,8,9], [0,1,2,3,4,5,6,7,8], [2,3,4,5,6,7,8,9],
   [1,2,3,4,5,6,7,8], [0,1,2,3,4,5,6,7], [2,3,5,6,7,8,9], [2,3,4,5,6,7,8], [1,2,3,4,6,7,8],
   [1,2,3,4,5,6,7], [0,1,2,3,4,5,6], [3,4,5,6,7,8], [2,3,5,6,7,8], [2,3,4,6,7,8], [2,3,4,5,6,7],
   [1,2,3,4,6,7], [1,2,3,4,5,7], [1,2,3,4,5,6], [3,5,6,7,8], [3,4,6,7,8], [3,4,5,6,7],
   [2,3,6,7,8], [2,3,5,6,7], [2,3,4,6,7], [2,3,4,5,7], [2,3,4,5,6], [1,2,3,4,7], [1,2,3,4,6],
   [1,2,3,4,5], [3,6,7,8], [3,5,6,7], [3,4,6,7], [3,4,5,7], [3,4,5,6], [2,3,6,7], [2,3,5,7],
   [2,3,5,6], [2,3,4,7], [2,3,4,6], [2,3,4,5], [1,2,3,4], [4,5,7], [3,6,7], [3,5,7], [3,5,6],
   [3,4,7], [3,4,6], [3,4,5], [2,3,7], [2,3,6], [2,3,5], [2,3,4], [5,7], [4,7], [4,5], [3,7],
   [3,6], [3,5], [3,4], [2,3], [7], [5], [4], [3], []]

def packed := get states (List.range 10)

set_option maxHeartbeats 1300000 in
theorem packed_spec : Represents (List.range 10) raw packed := by
  have hc : closed states = true := by decide +kernel
  exact correct hc (r := List.range 10) (by decide) 10 0 (Array.replicate 10 0) (by decide)

set_option maxHeartbeats 1300000 in
theorem packed_len : packed.len = 38829 := by decide +kernel

theorem length : raw.length = 38829 := packed_spec.len.symm.trans packed_len

end FivePointMonotone.Solutions.Orders.Enumeration.Bitmap
