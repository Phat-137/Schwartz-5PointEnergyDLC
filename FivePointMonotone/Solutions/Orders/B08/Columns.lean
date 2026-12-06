import FivePointMonotone.Solutions.Orders.B08.Kernel
import FivePointMonotone.Solutions.Geometry.G11

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank

def diagonal (ms : Array Mask) (s : ℕ) (e : Edge) (w : ℤ) (r : Row) (k : ℕ) :=
  if k != s then
    let a := edge k s
    (proper ms).foldl (fun r d => if !hasEdge d a then
      correction ms (put ms r 0 e d (-w)) a e d w else r) r
  else r

def colTerm (ms : Array Mask) (s : ℕ) (c : Mask) (r : Row) (v : ℕ × Edge × ℤ) :=
  let (t,e,w) := v
  if t != s then
    (proper ms).foldl (fun r d => if !hasEdge d (edge t s) then put ms r c e d w else r) r
  else vertices.foldl (diagonal ms s e w) r

def colMasks (ms : Array Mask) (i j k s : ℕ) :=
  if s == i || s == j || s == k then #[0] else ms

def columns (ms : Array Mask) (init : Array Row) :=
  triples.foldl (fun rs (i,j,k) => vertices.foldl (fun rs s =>
    (colMasks ms i j k s).foldl (fun rs c =>
      addRow rs (normalized ((variants i j k).foldl (colTerm ms s c) #[]))) rs) rs) init

lemma as_triple {a b c : ℕ} (h : (a,b,c) ∈ triples) :
    ∃ i j k : Vertex, i.val = a ∧ j.val = b ∧ k.val = c ∧ i < j ∧ j < k := by
  simp [triples,edges,vertices] at h
  exact ⟨⟨a,by omega⟩,⟨b,by omega⟩,⟨c,by omega⟩,rfl,rfl,rfl,by simp; omega,by simp; omega⟩

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)
namespace Lift

local notation "A" => scale (f := f) (X := X)

lemma diagTerm (δ : ℝ) (r : Row) (s k : Vertex) {e : ℕ} (he : e < 10) (w : ℤ) :
    rowValue (diagonal m.allowed s e w r k) (L.point δ) = rowValue r (L.point δ) +
      (if k ≠ s then ip X s k * force f X s k else 0) * (-w * L.P e / A) := by
  by_cases h : k = s
  · subst k; simp [diagonal]
  rw [diagonal,ite_eq_left (bne_iff_ne.mpr (mt Fin.ext h)),ite_eq_left h]
  dsimp only
  rw [gather _ _ _ (fun d => !hasEdge d (edge k s)) L.pre.v (-ip X k s * w * L.P e) ?_,
    L.forces k s h]
  · unfold force
    rw [Neighbors.sym X k s]
    ring
  · intro a d _
    split
    · rw [L.eval_corr _ _ _ _ h he,L.eval_put _ _ _ he,coord,L.pre.distanceEmpty,Int.cast_neg]
      ring
    · simp

lemma variant (δ : ℝ) (r : Row) (s t : Vertex) (c : Mask) (hc : t = s → c = 0)
    {e : ℕ} (he : e < 10) (w : ℤ) :
    rowValue (colTerm m.allowed s c r (t,e,w)) (L.point δ) = rowValue r (L.point δ) +
      L.pre.h c * (w * L.P e * stress f X t s) / A := by
  by_cases h : t = s
  · rw [hc h,L.pre.distanceEmpty]
    subst t
    simp only [colTerm,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,stress,↓reduceIte]
    rw [scan_vertices _ _ _ (fun b k => L.diagTerm δ b s k he w),
      ← Finset.sum_mul,← Finset.sum_filter,Finset.filter_ne']
    ring
  · simp only [colTerm,show (t.val != s.val) = true from bne_iff_ne.mpr (mt Fin.ext h),
      ↓reduceIte,stress,ite_eq_right h]
    rw [gather _ _ _ (fun d => !hasEdge d (edge t s)) L.pre.v (L.pre.h c * w * L.P e) ?_,
      L.forces t s h]
    · ring
    · intro b d _
      split
      · rw [L.eval_put _ _ _ he,coord]
        ring
      · simp

lemma columns_ok (δ : ℝ) {rs : Array Row} (h : validRows (fun r => rowValue r (L.point δ) = 0) rs) :
    validRows (fun r => rowValue r (L.point δ) = 0) (columns m.allowed rs) := by
  refine preserve _ _ _ ?_ h
  rintro rows hr ⟨a,b,c⟩ ht
  obtain ⟨i,j,k,rfl,rfl,rfl,hij,hjk⟩ := as_triple ht
  have hik := hij.trans hjk
  refine preserve _ _ _ ?_ hr
  intro rows hr s hs
  obtain ⟨s,rfl⟩ := as_vertex hs
  refine preserveA _ _ _ ?_ hr
  intro rows hr c hc
  have hi (h : i = s) : c = 0 := by subst i; simpa [colMasks] using hc
  have hj (h : j = s) : c = 0 := by subst j; simpa [colMasks] using hc
  have hk (h : k = s) : c = 0 := by subst k; simpa [colMasks] using hc
  apply added hr
  rw [Sparse.normalize]
  simp only [variants,List.foldl_cons,List.foldl_nil]
  rw [L.variant _ _ _ _ _ hk (edge_ok i j hij.ne),L.variant _ _ _ _ _ hj (edge_ok i k hik.ne),
    L.variant _ _ _ _ _ hi (edge_ok j k hjk.ne),L.p_ordered _ _ hij,L.p_ordered _ _ hik,
    L.p_ordered _ _ hjk,val_empty]
  norm_num
  have eq := g11.columns f X L.gale i j k s hij hjk
  linear_combination (L.pre.h c / A) * eq

end Lift

end
end FivePointMonotone.Solutions.Orders.Triple
