import FivePointMonotone.TaskStatements.Lifts
import Std.Data.HashMap.Lemmas
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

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
end FivePointMonotone.Solutions.Orders.Triple
