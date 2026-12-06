import FivePointMonotone.Solutions.Orders.B08.Comparisons

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank
open scoped Matrix

def face (e : ℕ) :=
  let (a,b) := edges[e]!
  edges.filter fun (i,j) => i != a && i != b && j != a && j != b

def labels (q : RankOrder) (e : ℕ) := (face e).map fun (i,j) => q[edge i j]!

def complement (q : RankOrder) (e : ℕ) := (labels q e).mergeSort

lemma face_spec {e : ℕ} (he : e < 10) : ∃ i j k : Vertex, i < j ∧ j < k ∧
    face e = [(i.val,j.val),(i.val,k.val),(j.val,k.val)] ∧
    (remaining i j k).getD 0 0 = first e ∧ (remaining i j k).getD 1 0 = second e :=
  (by decide : ∀ a : Fin 10, ∃ i j k : Vertex, i < j ∧ j < k ∧
    face a = [(i.val,j.val),(i.val,k.val),(j.val,k.val)] ∧
    (remaining i j k).getD 0 0 = first a ∧ (remaining i j k).getD 1 0 = second a) ⟨e,he⟩

/-- The three edge labels suffice. Neither an orientation nor a matching of
the vertices of the two triangles has to be chosen. -/
def gram3 (l : List ℝ) := 1 + 2*l.prod - (l.map (· ^ 2)).sum

lemma det_sq {X : Config} (hx : OnSphere X) (i j k : Vertex) :
    (tripleDet X i j k)^2 = gram3 [ip X i j,ip X i k,ip X j k] := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun p q => (![X i,X j,X k] q) p
  have he (a b : Fin 3) : (Uᵀ * U) a b = dot (![X i,X j,X k] a) (![X i,X j,X k] b) := by
    rw [Matrix.mul_apply]
    rfl
  change U.det ^ 2 = _
  rw [pow_two,← show (Uᵀ * U).det = U.det * U.det
    by rw [Matrix.det_mul,Matrix.det_transpose],Matrix.det_fin_three]
  simp only [he,Matrix.cons_val_zero,Matrix.cons_val_one,show (![X i,X j,X k] (2 : Fin 3)) = X k by rfl,hx i,hx j,hx k]
  have sym (x y : Point) : dot y x = dot x y := dotProduct_comm _ _
  simp only [gram3,ip,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,List.sum_cons,
    List.sum_nil,sym (X i) (X j),sym (X i) (X k),sym (X j) (X k)]
  ring

def faceRows (ms : Array Mask) (q : RankOrder) (init : Array Row) :=
  (List.range 10).foldl (fun rs e => (later e 10).foldl (fun rs a =>
    if complement q e == complement q a then
      ms.foldl (fun rs c => (proper ms).foldl (fun rs d =>
        addRow rs (put ms (put ms #[] c e d 1) c a d (-1))) rs) rs
    else rs) rs) init

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)

namespace Lift
include L in
lemma read_labels : ∃ u : ℕ → ℝ, ∀ i j : Vertex, i ≠ j → u (rank q i j) = ip X i j := by
  let S := {p : Vertex × Vertex // p.1 ≠ p.2}
  let r := fun p : S => rank q p.val.1 p.val.2
  let t := fun p : S => ip X p.val.1 p.val.2
  have h : Function.FactorsThrough t r :=
    fun a b eq => ((ranks L.realises) _ _ _ _ a.property b.property).2.mp eq
  exact ⟨Function.extend r t 0,fun i j hij => h.extend_apply 0 ⟨(i,j),hij⟩⟩

lemma equal_face (hx : OnSphere X) {e a : ℕ} (he : e < 10) (ha : a < 10)
    (h : complement q e = complement q a) : L.P e = L.P a := by
  obtain ⟨u,hu⟩ := L.read_labels
  obtain ⟨s,hs,hd⟩ := L.gale.complementary
  have eq (b : ℕ) (hb : b < 10) : gram3 ((labels q b).map u) = s^2 * (L.P b)^2 := by
    obtain ⟨i,j,k,hij,hjk,hspec,h₁,h₂⟩ := face_spec hb
    rw [labels,hspec]
    change gram3 [u (rank q i j),u (rank q i k),u (rank q j k)] = _
    rw [hu _ _ hij.ne,hu _ _ (hij.trans hjk).ne,hu _ _ hjk.ne,← det_sq hx,
      hd _ _ _ hij hjk,h₁,h₂,mul_pow,mul_pow,← pow_mul,Nat.mul_comm _ 2,pow_mul,neg_one_sq,
      one_pow,mul_one,P]
  have perm : (labels q e).Perm (labels q a) := by
    apply (List.mergeSort_perm _ _).symm.trans
    change (complement q e).Perm _
    rw [h]
    exact List.mergeSort_perm _ _
  have val : gram3 ((labels q e).map u) = gram3 ((labels q a).map u) := by
    rw [gram3,gram3,(perm.map u).prod_eq,((perm.map u).map (· ^ 2)).sum_eq]
  rw [eq _ he,eq _ ha] at val
  exact (sq_eq_sq₀ (L.p_pos he).le (L.p_pos ha).le).mp (mul_left_cancel₀ (pow_ne_zero 2 hs) val)

lemma faces_ok (hx : OnSphere X) (δ : ℝ) {rs : Array Row}
    (h : validRows (fun r => rowValue r (L.point δ) = 0) rs) :
    validRows (fun r => rowValue r (L.point δ) = 0) (faceRows m.allowed q rs) := by
  refine preserve _ _ _ ?_ h
  intro rows hr e he
  have he' := List.mem_range.mp he
  refine preserve _ _ _ ?_ hr
  intro rows hr a ha
  have ha' := (later_iff.mp ha).2
  split
  · rename_i eq
    have same := L.equal_face hx he' ha' (beq_iff_eq.mp eq)
    refine preserveA _ _ _ ?_ hr
    intro rows hr c _
    refine preserveA _ _ _ ?_ hr
    intro rows hr d _
    apply added hr
    rw [L.eval_put _ _ _ ha',L.eval_put _ _ _ he']
    simp [coord,same]
  · exact hr

end Lift

end
end FivePointMonotone.Solutions.Orders.Triple
