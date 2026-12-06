import FivePointMonotone.Solutions.Orders.B01.Columns

namespace FivePointMonotone.Solutions.Orders.Enumeration.Bitmap

open OrderCertificate

def wide := mask packed.len

def same (a b : ℕ) := wide ^^^ (packed.lt a b ||| packed.lt b a)

def anyOf {α : Type} (xs : List α) (f : α → ℕ) := (xs.map f).foldr (· ||| ·) 0

def allOf {α : Type} (xs : List α) (f : α → ℕ) := (xs.map f).foldr (· &&& ·) wide

def even := anyOf vertices fun c =>
  let ns := vertices.filter (· != c)
  allOf ns fun a => wide ^^^ (ns.map fun b => same (edge c a) (edge c b)).foldr (· ^^^ ·) 0

def inside (a b x y : ℕ) : ℕ :=
  let ok := fun z => (packed.lt z x &&& packed.lt z y) ||| (packed.lt x z &&& packed.lt y z)
  wide ^^^ (ok a ||| ok b)

def impossible := anyOf vertices fun c => anyOf edges fun (a,b) =>
  if a == c || b == c then 0 else
    let rest := exteriors a b c
    let i := rest[0]!
    let j := rest[1]!
    let ai := edge a i
    let bi := edge b i
    let aj := edge a j
    let bj := edge b j
    let ic := edge i c
    let jc := edge j c
    let u := inside ai bi aj bj
    let v := inside aj bj ai bi
    let opp := (packed.lt ai bi &&& packed.lt bj aj) ||| (packed.lt bi ai &&& packed.lt aj bj)
    same (edge c a) (edge c b) &&& ((wide ^^^ opp) ||| (packed.lt ic jc &&& u) |||
      (packed.lt jc ic &&& v) ||| (same ic jc &&& (u ^^^ v)))

def rev (i : ℕ) := edge (4 - edges[i]!.1) (4 - edges[i]!.2)

def smaller := (List.range 10).foldr (fun i x =>
  packed.lt i (rev i) ||| (same i (rev i) &&& x)) 0

def accepted := wide &&& smaller &&& (wide ^^^ even) &&& (wide ^^^ impossible)


variable {k : ℕ}

lemma wide_bit (hk : k < raw.length) : wide.testBit k = true := by
  simp [wide,packed_spec.len,hk]

lemma lt_bit (hk : k < raw.length) {a b : ℕ} (ha : a < 10) (hb : b < 10) :
    (packed.lt a b).testBit k = decide (raw[k][a]! < raw[k][b]!) :=
  packed_spec.lt k hk a (List.mem_range.mpr ha) b (List.mem_range.mpr hb)

lemma same_bit (hk : k < raw.length) {a b : ℕ} (ha : a < 10) (hb : b < 10) :
    (same a b).testBit k = (raw[k][a]! == raw[k][b]!) := by
  simp only [same,Nat.testBit_xor,Nat.testBit_or,wide_bit hk,lt_bit hk ha hb,lt_bit hk hb ha]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

lemma any_bit {α : Type} {xs : List α} {f : α → ℕ} {g : α → Bool}
    (h : ∀ x ∈ xs, (f x).testBit k = g x) :
    (anyOf xs f).testBit k = xs.any g := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih =>
    have rest := ih (fun y hy => h y (by simp [hy]))
    simp only [anyOf,List.map_cons,List.foldr_cons,Nat.testBit_or,List.any_cons] at *
    rw [h x (by simp),rest]

lemma all_bit (hk : k < raw.length) {α : Type} {xs : List α} {f : α → ℕ} {g : α → Bool}
    (h : ∀ x ∈ xs, (f x).testBit k = g x) :
    (allOf xs f).testBit k = xs.all g := by
  induction xs with
  | nil => exact wide_bit hk
  | cons x xs ih =>
    have rest := ih (fun y hy => h y (by simp [hy]))
    simp only [allOf,List.map_cons,List.foldr_cons,Nat.testBit_and,List.all_cons] at *
    rw [h x (by simp),rest]

lemma parity_bit {xs : List ℕ} {f : ℕ → ℕ} {g : ℕ → Bool}
    (h : ∀ x ∈ xs, (f x).testBit k = g x) :
    ((xs.map f).foldr (· ^^^ ·) 0).testBit k = (xs.countP g % 2 != 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.foldr_cons,Nat.testBit_xor,h x (by simp),
      ih (fun y hy => h y (by simp [hy])),List.countP_cons]
    cases g x <;> apply Bool.eq_iff_iff.mpr <;> simp
    omega

lemma even_bit (hk : k < raw.length) :
    even.testBit k = evenNeighborPairs raw[k] := by
  have bounds : vertices.all (fun c => (vertices.filter (· != c)).all
      fun a => edge c a < 10) = true := by decide +kernel
  simp only [List.all_eq_true,decide_eq_true_eq] at bounds
  unfold even evenNeighborPairs
  apply any_bit
  intro c hc
  apply all_bit hk
  intro a ha
  rw [Nat.testBit_xor,wide_bit hk]
  rw [parity_bit (g := fun b => raw[k][edge c a]! == raw[k][edge c b]!)
    (fun b hb => same_bit hk (bounds c hc a ha) (bounds c hc b hb))]
  have inv (n : ℕ) : (true ^^ (n != 0)) = (n == 0) := by
    change (true ^^ (!(n == 0))) = (n == 0)
    cases n == 0 <;> rfl
  exact inv _

private lemma inside_bit (hk : k < raw.length) {a b x y : ℕ}
    (ha : a < 10) (hb : b < 10) (hx : x < 10) (hy : y < 10) :
    (inside a b x y).testBit k =
      (min raw[k][x]! raw[k][y]! ≤ min raw[k][a]! raw[k][b]! &&
       max raw[k][a]! raw[k][b]! ≤ max raw[k][x]! raw[k][y]!) := by
  simp only [inside,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,wide_bit hk,
    lt_bit hk ha hx,lt_bit hk ha hy,lt_bit hk hx ha,lt_bit hk hy ha,
    lt_bit hk hb hx,lt_bit hk hb hy,lt_bit hk hx hb,lt_bit hk hy hb]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

private lemma exterior_bounds (c : ℕ) (hc : c ∈ vertices) (a b : ℕ) (hab : (a,b) ∈ edges)
    (h : (a == c || b == c) = false) :
    let i := (exteriors a b c)[0]!
    let j := (exteriors a b c)[1]!
    edge c a < 10 ∧ edge c b < 10 ∧ edge a i < 10 ∧ edge b i < 10 ∧
    edge a j < 10 ∧ edge b j < 10 ∧ edge i c < 10 ∧ edge j c < 10 := by
  have checked : vertices.all (fun r => edges.all fun (s,t) =>
      if s == r || t == r then true else
      let i := (exteriors s t r)[0]!
      let j := (exteriors s t r)[1]!
      decide (edge r s < 10 ∧ edge r t < 10 ∧ edge s i < 10 ∧ edge t i < 10 ∧
        edge s j < 10 ∧ edge t j < 10 ∧ edge i r < 10 ∧ edge j r < 10)) = true := by
    decide +kernel
  simpa [h] using List.all_eq_true.mp (List.all_eq_true.mp checked c hc) (a,b) hab

lemma impossible_bit (hk : k < raw.length) :
    impossible.testBit k = impossibleNeighborPair raw[k] := by
  unfold impossible impossibleNeighborPair
  apply any_bit
  intro c hc
  apply any_bit
  rintro ⟨a,b⟩ hab
  cases h : (a == c || b == c) with
  | true => simp [h]
  | false =>
    obtain ⟨ca,cb,ai,bi,aj,bj,ic,jc⟩ := exterior_bounds c hc a b hab h
    simp only [h,Bool.false_or,Bool.false_eq_true,↓reduceIte,Nat.testBit_and,
      Nat.testBit_or,Nat.testBit_xor,wide_bit hk,same_bit hk ca cb,same_bit hk ic jc,
      lt_bit hk ai bi,lt_bit hk bi ai,lt_bit hk aj bj,lt_bit hk bj aj,
      lt_bit hk ic jc,lt_bit hk jc ic,inside_bit hk ai bi aj bj,inside_bit hk aj bj ai bi]
    have diff (x y : Bool) : (x ^^ y) = (x != y) := by cases x <;> cases y <;> rfl
    by_cases e : raw[k][edge c a]! = raw[k][edge c b]! <;> simp [diff,e]

private lemma flipped (q : RankOrder) {i : ℕ} (hi : i < 10) :
    (opposite q)[i]! = q[rev i]! := by
  have len : edges.length = 10 := by decide
  simp [opposite,oriented,rev,len,hi]

lemma smaller_bit (hk : k < raw.length) :
    smaller.testBit k = lexSmaller raw[k] (opposite raw[k]) := by
  have safe : (List.range 10).all (fun i => rev i < 10) = true := by decide +kernel
  suffices aux : ∀ l : List ℕ, (∀ i ∈ l, i < 10) →
      (l.foldr (fun i x => packed.lt i (rev i) ||| (same i (rev i) &&& x)) 0).testBit k =
      ((l.find? fun i => raw[k][i]! != (opposite raw[k])[i]!).any fun i =>
        raw[k][i]! < (opposite raw[k])[i]!) from aux _ (fun _ h => List.mem_range.mp h)
  intro l
  induction l with
  | nil => simp
  | cons i t ih =>
    intro h
    have hi := h i (by simp)
    have hj := of_decide_eq_true (List.all_eq_true.mp safe i (List.mem_range.mpr hi))
    rw [List.foldr_cons,Nat.testBit_or,Nat.testBit_and,lt_bit hk hi hj,
      same_bit hk hi hj,ih (fun j hj' => h j (by simp [hj']))]
    by_cases e : raw[k][i]! = raw[k][rev i]!
    · rw [List.find?_cons_of_neg (by simp [flipped _ hi,e])]
      simp [e]
    · rw [List.find?_cons_of_pos (by simp [flipped _ hi,e])]
      simp [e,flipped _ hi]

theorem accepted_bit (hk : k < raw.length) : accepted.testBit k = eligible raw[k] := by
  have h : raw[k] ∈ raw := List.getElem_mem hk
  simp only [accepted,Nat.testBit_and,Nat.testBit_xor,wide_bit hk,even_bit hk,
    impossible_bit hk,smaller_bit hk,eligible,valid h,ordered h]
  simp [Bool.and_comm,Bool.and_assoc,Bool.and_left_comm]

end FivePointMonotone.Solutions.Orders.Enumeration.Bitmap
