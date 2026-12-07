import FivePointMonotone.Solutions.Orders.B01.Screen

namespace FivePointMonotone.Solutions.Orders.Enumeration.Decimal

open OrderCertificate Bitmap

/-- Moving down one layer adds one in precisely the places that remain.
The precomputed lists can therefore be shared at all starting levels. -/
def advance (r : List ℕ) : ℕ :=
  ((List.range 10).map fun i => if i ∈ r then 10^(9-i) else 0).sum

/- Multiplication recurses on its right argument. Keep the large place
values on the left, so a symbolic digit never unfolds a billion additions. -/
def digits (r : List ℕ) (n : ℕ) (q : RankOrder) : ℕ :=
  ((List.range 10).map fun i => if i ∈ r then 10^(9-i)*(q[i]!-n) else 0).sum

def extendCodes (r : List ℕ) (f : List ℕ → List ℕ) : List ℕ :=
  if r = [] then [0] else
    (layers r).flatMap fun l =>
      let u := dropLayer r l
      (f u).map (advance u + ·)

def table (rs : List (List ℕ)) : List (List ℕ × List ℕ) :=
  rs.foldr (fun r t => (r,extendCodes r fun u => (t.lookup u).getD []) :: t) []

def lookup (rs : List (List ℕ)) (r : List ℕ) := ((table rs).lookup r).getD []

lemma lift {r l : List ℕ} {k n : ℕ} {p q : RankOrder} (hr : ∀ i ∈ r, i < 10)
    (h : q ∈ generate k (n+1) (dropLayer r l) (assign p n l)) :
    digits r n q = advance (dropLayer r l) + digits (dropLayer r l) (n+1) q := by
  have t := output (fun i hi => hr i (dropped.mp hi).1) h
  unfold digits advance
  rw [← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  by_cases m : i ∈ l
  · have he := t.fixed i lt (by simp [dropped,m])
    rw [assigned p n l lt,ite_eq_left m] at he
    simp [dropped,m,he]
  · by_cases h' : i ∈ r
    · have le := t.lower i (dropped.mpr ⟨h',m⟩)
      rw [show q[i]!-n = 1 + (q[i]!-(n+1)) from by omega]
      simp [dropped,h',m,mul_add]
    · simp [dropped,h']

lemma codes {rs : List (List ℕ)} (hc : closed rs = true) {r : List ℕ} (hr : r ∈ rs)
    (k n : ℕ) (p : RankOrder) (hk : r.length ≤ k) :
    lookup rs r = (generate k n r p).map (digits r n) := by
  induction rs generalizing r k n p with
  | nil => simp at hr
  | cons u rs ih =>
    simp only [closed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
      List.contains_iff_mem] at hc
    by_cases eq : r = u
    · subst u
      have e : lookup (r :: rs) r = extendCodes r (lookup rs) := by
        simp [lookup,table]
        rfl
      rw [e]
      by_cases he : r = []
      · subst r
        cases k <;> simp [generate,extendCodes,digits,List.range_succ]
      cases k with
      | zero => simp_all
      | succ k =>
        rw [generate,ite_eq_right he,extendCodes,ite_eq_right he,List.map_flatMap]
        apply congrArg List.flatten
        apply List.map_congr_left
        intro l hl
        have h := hc.2 l hl
        dsimp only
        rw [ih hc.1.1 h.2 k (n+1) (assign p n l) (by omega),List.map_map]
        exact List.map_congr_left fun _ hq => (lift hc.1.2 hq).symm
    · have e : lookup (u :: rs) r = lookup rs r := by
        simp [lookup,table,List.lookup_cons,show (r == u) = false by simpa using eq]
      rw [e]
      exact ih hc.1.1 (by simpa [eq] using hr) k n p hk

def encode := digits (List.range 10) 0

def unpack (z : ℕ) : RankOrder :=
  ((List.range 10).map fun i => (z / 10^(9-i)) % 10).toArray

/- Compare each integer directly against the ten digits. This avoids
constructing a second 15850-row array table during reduction. -/
def isCode (z : ℕ) : List ℕ → Bool
  | [a,b,c,d,e,f,g,h,i,j] =>
      Nat.ble a 9 && Nat.ble b 9 && Nat.ble c 9 && Nat.ble d 9 && Nat.ble e 9 &&
      Nat.ble f 9 && Nat.ble g 9 && Nat.ble h 9 && Nat.ble i 9 && Nat.ble j 9 &&
      (z == 1000000000*a + (100000000*b + (10000000*c + (1000000*d +
        (100000*e + (10000*f + (1000*g + (100*h + (10*i + j)))))))))
  | _ => false

lemma isCode_sound {z : ℕ} {xs : List ℕ} (h : isCode z xs = true) :
    (unpack z).toList = xs := by
  unfold isCode at h
  split at h
  · rename_i a b c d e f g h' i j
    simp only [Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hg⟩,hh⟩,hi⟩,hj⟩,hz⟩ := h
    norm_num [unpack,List.range_succ]
    omega
  · contradiction

lemma inverse_of_valid {q : RankOrder} (sz : q.size = 10)
    (bound : ∀ i < 10, q[i]! < 10) : unpack (encode q) = q := by
  have vals : q.toList = (List.range 10).map (fun i => q[i]!) := by
    apply List.ext_getElem
    · simp [sz]
    · intro i hi _
      have lt : i < q.size := by simpa using hi
      simp [getElem!_pos q i lt]
  apply Array.toList_inj.mp
  rw [vals]
  apply isCode_sound
  simp only [List.range_succ,List.range_zero,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,isCode,Bool.and_eq_true,Nat.ble_eq,
    beq_iff_eq]
  constructor
  · repeat' apply And.intro
    all_goals exact Nat.le_of_lt_succ (bound _ (by decide))
  · norm_num [encode,digits,List.range_succ]

lemma inverse {q : RankOrder} (h : q ∈ raw) : unpack (encode q) = q := by
  have u := output (fun i hi => List.mem_range.mp hi) h
  exact inverse_of_valid (u.size (by decide)) fun i hi => u.upper i (List.mem_range.mpr hi)

def select : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a::l, i => if accepted.testBit i then a::select l (i+1) else select l (i+1)

def selected := select (lookup states (List.range 10)) 0

lemma select_eq (l : List RankOrder) (i : ℕ)
    (h : ∀ j (hj : j < l.length), accepted.testBit (i+j) = eligible l[j]) :
    select (l.map encode) i = (l.filter eligible).map encode := by
  induction l generalizing i with
  | nil => rfl
  | cons q l ih =>
    have h0 := h 0 (by simp)
    have hs := ih (i+1) (fun j hj => by
      have t := h (j+1) (by simpa using hj)
      rw [List.getElem_cons_succ] at t
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using t)
    simp only [Nat.add_zero,List.getElem_cons_zero] at h0
    rw [List.map_cons,select,h0,hs,List.filter_cons]
    split <;> rfl

set_option maxHeartbeats 1600000 in
theorem selected_eq : selected = (raw.filter eligible).map encode := by
  have hc : closed states = true := by decide +kernel
  rw [selected,codes hc (r := List.range 10) (by decide) 10 0
    (Array.replicate 10 0) (by decide)]
  exact select_eq raw 0 (by intro i hi; rw [zero_add,accepted_bit hi])

theorem recover : (selected.map unpack).Perm canonical := by
  rw [selected_eq,List.map_map]
  have e : (raw.filter eligible).map (unpack ∘ encode) = raw.filter eligible := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    exact fun _ h => inverse (List.mem_filter.mp h).1
  rw [e]
  exact (List.mergeSort_perm _ _).symm

private def agree : List ℕ → List ℕ → Bool
  | [], [] => true
  | a::as', b::bs => (a == b) && agree as' bs
  | _, _ => false

private lemma agree_eq {a b : List ℕ} (h : agree a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | contradiction
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      simp only [agree,Bool.and_eq_true,beq_iff_eq] at h
      rw [h.1,ih h.2]

/-- Stable binary partitions. We only use the permutation invariant.
The final comparison with the table determines whether the ordering worked. -/
def passes (lo : ℕ) (xs : List ℕ) : ℕ → List ℕ
  | 0 => xs
  | n+1 =>
    let p := (passes lo xs n).partition fun x => !(x.testBit (lo+n))
    p.1 ++ p.2

lemma reorders (lo : ℕ) (xs : List ℕ) (n : ℕ) : (passes lo xs n).Perm xs := by
  induction n with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    rw [passes,List.partition_eq_filter_filter]
    exact (List.filter_append_perm _ _).trans ih

open Lean in
elab "afterBits% " n:num : term => do
  let a := (passes 0 selected n.getNat).toArray
  let groups := (List.range ((a.size+127)/128)).map fun k =>
    (a.extract (k*128) ((k+1)*128)).toList
  return mkApp2 (mkConst ``List.flatten [.zero]) (toTypeExpr Nat) (toExpr groups)

private lemma checked (lo : ℕ) {xs ys : List ℕ}
    (h : agree ys (passes lo xs 4) = true) : ys.Perm xs :=
  (List.Perm.of_eq (agree_eq h)).trans (reorders _ _ _)

/- The checkpoints are hints. Checking a few bits per declaration bounds
the memory occupied by the kernel's reduction cache. -/
section
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 65536
private noncomputable def stage0 : List ℕ := afterBits% 0
private theorem base : stage0 = selected := agree_eq (by decide +kernel)

private noncomputable def stage4 : List ℕ := afterBits% 4
private theorem part4 : stage4.Perm stage0 :=
  checked 0 (by decide +kernel)

private noncomputable def stage8 : List ℕ := afterBits% 8
private theorem part8 : stage8.Perm stage4 :=
  checked 4 (by decide +kernel)

private noncomputable def stage12 : List ℕ := afterBits% 12
private theorem part12 : stage12.Perm stage8 :=
  checked 8 (by decide +kernel)

private noncomputable def stage16 : List ℕ := afterBits% 16
private theorem part16 : stage16.Perm stage12 :=
  checked 12 (by decide +kernel)

private noncomputable def stage20 : List ℕ := afterBits% 20
private theorem part20 : stage20.Perm stage16 :=
  checked 16 (by decide +kernel)

private noncomputable def stage24 : List ℕ := afterBits% 24
private theorem part24 : stage24.Perm stage20 :=
  checked 20 (by decide +kernel)

private noncomputable def stage28 : List ℕ := afterBits% 28
private theorem part28 : stage28.Perm stage24 :=
  checked 24 (by decide +kernel)

noncomputable def sortedKeys : List ℕ := afterBits% 32
private theorem part32 : sortedKeys.Perm stage28 :=
  checked 28 (by decide +kernel)

end

theorem keys_perm : (sortedKeys.map unpack).Perm canonical := by
  have h : sortedKeys.Perm selected :=
    part32.trans <| part28.trans <| part24.trans <| part20.trans <|
      part16.trans <| part12.trans <| part8.trans <| part4.trans <| List.Perm.of_eq base
  exact (h.map unpack).trans recover

def aligned : List ℕ → List RankOrder → Bool
  | [], [] => true
  | z::zs, q::qs => isCode z q.toList && aligned zs qs
  | _, _ => false

lemma aligned_eq {zs : List ℕ} {qs : List RankOrder} (h : aligned zs qs = true) :
    zs.map unpack = qs := by
  induction zs generalizing qs with
  | nil => cases qs <;> simp_all [aligned]
  | cons z zs ih =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      obtain ⟨hz,ht⟩ := Bool.and_eq_true_iff.mp h
      rw [List.map_cons,ih ht,Array.toList_inj.mp (isCode_sound hz)]

theorem perm_of_aligned {qs : List RankOrder} (h : aligned sortedKeys qs = true) :
    qs.Perm canonical := (aligned_eq h) ▸ keys_perm

open Lean in
elab "registeredRanks%" : term => do
  let some (.lit (.strVal s)) := (← getConstInfo ``candidateText).value?
    | throwError "expected the registered literal candidate table"
  let qs ← IO.ofExcept (decodeIndex s)
  let blocks := qs.toArray
  let groups := (List.range ((blocks.size+127)/128)).map fun k =>
    (blocks.extract (k*128) ((k+1)*128)).toList
  return mkApp2 (mkConst ``List.flatten [.zero]) (toTypeExpr RankOrder) (toExpr groups)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
/-- Only raw data, read with the existing decoder. None of the comparisons
or enumeration results are taken from the file. -/
noncomputable def registered : List RankOrder := registeredRanks%

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 65536 in
theorem aligned_registered : aligned sortedKeys registered = true := by decide +kernel

theorem listed : registered.Perm canonical := perm_of_aligned aligned_registered

end FivePointMonotone.Solutions.Orders.Enumeration.Decimal
