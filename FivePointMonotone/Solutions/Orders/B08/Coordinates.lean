import FivePointMonotone.Solutions.Orders.B08.Chain

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank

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
end FivePointMonotone.Solutions.Orders.Triple
