import FivePointMonotone.Solutions.Orders.B08.Coordinates

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank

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
end FivePointMonotone.Solutions.Orders.Triple
