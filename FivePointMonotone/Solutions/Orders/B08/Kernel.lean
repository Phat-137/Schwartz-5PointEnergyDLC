import FivePointMonotone.Solutions.Orders.B08.Fold

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank

/-- The nonconstant part of a Gram entry, times the other two factors. -/
def correction (ms : Array Mask) (r : Row) (a e : Edge) (d : Mask) (w : ℤ) :=
  ms.foldl (fun r c => if hasEdge c a then put ms r c e d w else r) r

def kernelTerm (ms : Array Mask) (i j : ℕ) (d : Mask) (r : Row) (k : ℕ) :=
  if k != j then
    let e := edge k j
    let w := sign k j
    let t := put ms r 0 e d w
    if i != k then correction ms t (edge i k) e d (-w) else t
  else r

def kernelRows (ms : Array Mask) : Array Row :=
  vertices.foldl (fun rs i => vertices.foldl (fun rs j => (proper ms).foldl
    (fun rs d => addRow rs (normalized (vertices.foldl (kernelTerm ms i j d) #[]))) rs) rs) #[]

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)
namespace Lift

lemma eval_corr (δ : ℝ) (r : Row) (i k : Vertex) (h : i ≠ k)
    {e : ℕ} (he : e < 10) (d : Mask) (w : ℤ) :
    rowValue (correction m.allowed r (edge i k) e d w) (L.point δ) =
      rowValue r (L.point δ) + (1 - ip X i k) * (w * L.P e * L.pre.v d) := by
  rw [← L.gram i k h]
  apply gather
  intro s c _
  split
  · rw [L.eval_put _ _ _ he,coord]
    ring
  · simp

lemma eval_kernelTerm (δ : ℝ) (r : Row) (i j k : Vertex) (d : Mask) :
    rowValue (kernelTerm m.allowed i j d r k) (L.point δ) = rowValue r (L.point δ) +
      ip X i k * plucker L.gale.data k j * L.pre.v d := by
  by_cases hkj : k = j
  · subst k
    simp [kernelTerm,plucker,mul_comm]
  have he := edge_ok _ _ hkj
  rw [kernelTerm,ite_eq_left (bne_iff_ne.mpr (mt Fin.ext hkj))]
  dsimp only
  rw [← L.signed _ _ hkj]
  by_cases hik : i = k
  · subst i
    have h1 : ip X k k = 1 := by simpa [L.pre.distanceEmpty] using L.pre.gram k k
    simp [L.eval_put _ _ _ he,coord,L.pre.distanceEmpty,h1,mul_assoc]
  · rw [ite_eq_left (bne_iff_ne.mpr (mt Fin.ext hik)),L.eval_corr _ _ _ _ hik he,
      L.eval_put _ _ _ he,coord,L.pre.distanceEmpty,Int.cast_neg]
    ring

lemma kernel (δ : ℝ) : validRows (fun r => rowValue r (L.point δ) = 0) (kernelRows m.allowed) := by
  unfold kernelRows
  refine preserve _ _ _ ?_ (by simp [validRows])
  intro rs h i hi
  obtain ⟨i,rfl⟩ := as_vertex hi
  refine preserve _ _ _ ?_ h
  intro rs h j hj
  obtain ⟨j,rfl⟩ := as_vertex hj
  refine preserveA _ _ _ ?_ h
  intro rs h d _
  apply added h
  rw [Sparse.normalize,scan_vertices _ _ (fun k => ip X i k * plucker L.gale.data k j * L.pre.v d)
    (fun r k => L.eval_kernelTerm δ r i j k d),← Finset.sum_mul,L.gale.gramKernel]
  simp

end Lift

end
end FivePointMonotone.Solutions.Orders.Triple
