import FivePointMonotone.Solutions.Orders.B08.Sparse

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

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
end FivePointMonotone.Solutions.Orders.Triple
