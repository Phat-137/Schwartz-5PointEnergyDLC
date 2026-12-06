import FivePointMonotone.Solutions.Orders.B08.Comparisons

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank

abbrev Term := Mask × Edge × ℤ

def encode (ms : Array Mask) (r : DistanceRow) : Row :=
  r.map fun (c,e,w) => ((maskIndex ms).getD c 0 * 10 + e,w)

def decode (ms : Array Mask) (r : Row) : DistanceRow :=
  r.map fun (k,w) => (ms[k/10]!,k%10,w)

def choices (ms : Array Mask) (r : DistanceRow) :=
  if r.any (fun (h,_,_) => h != 0) then #[0] else ms

def combine (ms : Array Mask) (c d : Mask) (r : DistanceRow) : Row :=
  r.foldl (fun row (h,e,w) => put ms row (if h == 0 then c else h) e d w) #[]

def distances (ms : Array Mask) : Array Row :=
  (distanceRows ms 1 5).foldl (fun rs raw =>
    let r := decode ms (normalized (encode ms raw))
    (choices ms r).foldl (fun rs c => (proper ms).foldl (fun rs d =>
      addRow rs (normalized (combine ms c d r))) rs) rs) #[]

def Legal (ms : Array Mask) (t : Term) := t.1 ∈ ms ∧ t.2.1 < 10

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)
namespace Lift

def price (t : Term) := (t.2.2 : ℝ) * (L.pre.h t.1 * L.P t.2.1)

def cost (l : List Term) := (l.map L.price).sum

def Good (r : DistanceRow) : Prop :=
  (∀ t ∈ r.toList, Legal m.allowed t) ∧ 0 ≤ L.cost r.toList

def twoPoint (j : ℕ) := L.pre.h m.allowed[j/10]! * L.P (j%10)

lemma transfer (r : DistanceRow) (hr : ∀ t ∈ r.toList, Legal m.allowed t) :
    L.cost (decode m.allowed (normalized (encode m.allowed r))).toList = L.cost r.toList := by
  have decoded (b : Row) : L.cost (decode m.allowed b).toList = rowValue b L.twoPoint := by
    simp [cost,decode,rowValue,List.map_map,Function.comp_def,price,twoPoint]
  rw [decoded,Sparse.normalize]
  simp only [rowValue,cost,encode,Array.toList_map,List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨c,e,w⟩ ht
  obtain ⟨hc,he⟩ := hr _ ht
  change c ∈ m.allowed at hc
  change e < (10 : ℕ) at he
  have h : m.allowed[(maskIndex m.allowed).getD c 0]! = c := (locate hc).2
  let i := (maskIndex m.allowed).getD c 0
  have eq (k b : ℕ) (hb : b < 10) : (k*10+b)/10 = k ∧ (k*10+b)%10 = b := by omega
  simp only [Function.comp_apply,price,twoPoint,(eq i e he).1,(eq i e he).2,h,i]

lemma combine_cost (δ : ℝ) (r : DistanceRow) (c d : Mask)
    (hc : c ∈ choices m.allowed r) (he : ∀ t ∈ r.toList, t.2.1 < 10) :
    rowValue (combine m.allowed c d r) (L.point δ) =
      L.cost r.toList * (L.pre.h c * L.pre.v d) := by
  rw [combine,← Array.foldl_toList,total _ _ _ (fun t => L.price t * (L.pre.h c * L.pre.v d)) ?_,
    val_empty,zero_add,List.sum_map_mul_right]
  · rfl
  rintro b ⟨h,e,w⟩ ht
  rw [L.eval_put _ _ _ (show e < 10 from he _ ht)]
  by_cases h0 : h = 0
  · subst h
    simp only [beq_self_eq_true,↓reduceIte,price,coord,L.pre.distanceEmpty]
    ring
  · have ha : r.any (fun (a,_,_) => a != 0) = true :=
      Array.any_eq_true'.mpr ⟨(h,e,w),by simpa using ht,bne_iff_ne.mpr h0⟩
    have hz : c = 0 := by simpa [choices,ha] using hc
    simp only [hz,beq_eq_false_iff_ne.mpr h0,Bool.false_eq_true,↓reduceIte,price,coord,
      L.pre.distanceEmpty]
    ring

lemma distances_ok (δ : ℝ) (good : ∀ r ∈ distanceRows m.allowed 1 5, L.Good r) :
    L.inequalities δ (distances m.allowed) := by
  refine preserveA _ _ _ ?_ (by simp [inequalities,validRows])
  intro rows hr raw hraw
  dsimp only
  refine preserveA _ _ _ ?_ hr
  intro rows hr c hc
  refine preserveA _ _ _ ?_ hr
  intro rows hr d _
  apply added hr
  rw [Sparse.normalize,L.combine_cost _ _ _ _ hc ?_,L.transfer _ (good _ hraw).1]
  · exact mul_nonneg (good _ hraw).2
      (mul_nonneg (L.pre.distanceSupport c).1 (L.pre.forceSupport d).1)
  · simp only [decode,Array.toList_map,List.mem_map]
    rintro _ ⟨⟨k,w⟩,_,rfl⟩
    exact Nat.mod_lt _ (by decide)

end Lift

end
end FivePointMonotone.Solutions.Orders.Triple
