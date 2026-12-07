import FivePointMonotone.TaskStatements.Lifts
import FivePointMonotone.Solutions.Geometry.G20
import Mathlib.Tactic.FinCases

namespace FivePointMonotone.Solutions.Main.Balance

open FivePointMonotone.Geometry OrderCertificate

/-! A test using only the order of the edges. Each column of the
Plücker matrix is orthogonal to *every* Gram row. Pick two rows per
column, allowing repetitions. No invertibility of the choices is needed. -/

abbrev Choice := (Vertex → Vertex) × (Vertex → Vertex)

def twice (a : Vertex → Vertex) : Choice := (a,a)

def reversal := twice ![4,3,2,1,0]

def choices : List Choice :=
  [reversal, twice ![4,3,3,2,0], twice ![3,4,2,0,1], twice ![3,2,4,0,2],
   twice ![4,1,3,2,0], twice ![1,0,4,2,2], twice ![3,1,4,0,2], twice ![2,2,0,4,3],
   (![0,1,2,1,2], ![3,3,4,4,4]), (![2,1,0,0,1], ![3,4,4,4,2])]

def pairs : List (Vertex × Vertex) :=
  (List.finRange 5).flatMap fun i =>
    ((List.finRange 5).filter (i < ·)).map fun j => (i,j)

lemma mem_pairs (i j : Vertex) : (i,j) ∈ pairs ↔ i < j := by
  simp [pairs]

/-- The diagonal has value one and is strictly above every edge. -/
def le (q : RankOrder) (i j k l : Vertex) : Bool :=
  if k = l then true else if i = j then false else !(decide (q[edge k l]! < q[edge i j]!))

/-- Compare the unordered pair of entries by either matching. -/
def matchRows {α : Type} (conj disj : α → α → α)
    (cmp : Vertex → Vertex → Vertex → Vertex → α) (a : Choice) (i j : Vertex) : α :=
  disj (conj (cmp (a.1 i) j (a.1 j) i) (cmp (a.2 i) j (a.2 j) i))
       (conj (cmp (a.1 i) j (a.2 j) i) (cmp (a.2 i) j (a.1 j) i))

def dominates (q : RankOrder) (a : Choice) := matchRows (· && ·) (· || ·) (le q) a

def obstruction (q : RankOrder) (a : Choice) : Bool :=
  (pairs.all fun (i,j) => dominates q a i j) ^^
    (pairs.all fun (i,j) => dominates q a j i)

def ruledOut (q : RankOrder) := choices.any (obstruction q)

section
variable {f : ℝ → ℝ} {X : Config} {q : RankOrder}

private lemma edge_ok (i j : Vertex) (h : i ≠ j) : edge i j < 10 :=
  (by decide : ∀ a b : Vertex, a ≠ b → edge a b < 10) i j h

private lemma edge_ip (X : Config) (i j : Vertex) (h : i ≠ j) :
    edgeInner X (edge i j) = ip X i j := by
  have sym (a b) : ip X a b = ip X b a := by unfold ip dot; simp [mul_comm]
  fin_cases i <;> fin_cases j <;> first | rfl | exact sym _ _ | exact (h rfl).elim

lemma le_iff (hx : Valid X) (hr : Realizes X q) (i j k l : Vertex) :
    le q i j k l = true ↔ ip X i j ≤ ip X k l := by
  have diag (a) : ip X a a = 1 := hx.1 a
  have off (a b) (h : a ≠ b) : ip X a b < 1 := (Solutions.Foundation.f1.bounds X hx a b h).2
  by_cases h : k = l
  · subst l
    by_cases t : i = j
    · subst j; simp [le,diag]
    · simp [le,diag,(off i j t).le]
  · by_cases t : i = j
    · subst j; simp [le,h,diag,not_le.mpr (off k l h)]
    have e := hr _ (edge_ok k l h) _ (edge_ok i j t)
    rw [edge_ip _ k l h,edge_ip _ i j t] at e
    simp [le,h,t,← e]

noncomputable def entry (X : Config) (a : Choice) (i j : Vertex) : ℝ :=
  ip X (a.1 i) j + ip X (a.2 i) j

lemma comparison (hx : Valid X) (hr : Realizes X q) (a : Choice) (i j : Vertex)
    (h : dominates q a i j = true) :
    entry X a i j ≤ entry X a j i ∧
    (entry X a i j = entry X a j i → dominates q a j i = true) := by
  simp only [dominates,matchRows,Bool.or_eq_true,Bool.and_eq_true,le_iff hx hr,entry] at *
  rcases h with ⟨h,k⟩ | ⟨h,k⟩
  · exact ⟨add_le_add h k,fun e => Or.inl ⟨by linarith,by linarith⟩⟩
  · exact ⟨by linarith,fun e => Or.inr ⟨by linarith,by linarith⟩⟩

/-- Pairing with a matrix of positive upper entries cannot vanish on
a nonzero antisymmetric difference of one sign. -/
lemma rigid (d : OrderedGaleData f X) (A : Vertex → Vertex → ℝ)
    (zero : ∑ i, ∑ j, plucker d.data i j * A i j = 0)
    (leA : ∀ i j, i < j → A i j ≤ A j i) :
    ∀ i j, i < j → A i j = A j i := by
  have skew (i j) : plucker d.data j i = -plucker d.data i j := by unfold plucker; ring
  let D := fun i j => plucker d.data i j * (A j i - A i j)
  have pos (i j : Vertex) (h : i < j) : 0 ≤ D i j :=
    mul_nonneg (d.positive i j h).le (sub_nonneg.mpr (leA i j h))
  have nn (i j) : 0 ≤ D i j := by
    rcases lt_trichotomy i j with h|h|h
    · exact pos i j h
    · subst j; simp [D]
    · have e : D i j = D j i := by unfold D; rw [skew i j]; ring
      exact e.symm ▸ pos j i h
  have total : ∑ i, ∑ j, D i j = 0 := by
    simp only [D,mul_sub,Finset.sum_sub_distrib,zero,sub_zero]
    rw [Finset.sum_comm]
    simp_rw [show ∀ i j, plucker d.data i j * A j i = -(plucker d.data j i * A j i) from
      fun i j => by rw [skew i j]; ring,Finset.sum_neg_distrib,zero,neg_zero]
  have each := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => nn i j)).mp total
  intro i j h
  have ij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp
    (each i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ij).resolve_left (d.positive i j h).ne')).symm


theorem no_obstruction (hx : Valid X) (hr : Realizes X q) (d : OrderedGaleData f X)
    (a : Choice) : obstruction q a = false := by
  have kernel (u : Vertex → Vertex) (i : Vertex) :
      ∑ j, plucker d.data i j * ip X (u i) j = 0 := by
    rw [← neg_eq_zero,← Finset.sum_neg_distrib]
    exact (Finset.sum_congr rfl fun j _ => show -(plucker d.data i j * ip X (u i) j) =
      ip X (u i) j * plucker d.data j i by unfold plucker; ring).trans (d.gramKernel (u i) i)
  have zero : ∑ i, ∑ j, plucker d.data i j * entry X a i j = 0 := by
    simp only [entry,mul_add,Finset.sum_add_distrib,kernel a.1,kernel a.2,Finset.sum_const_zero,
      add_zero]
  have zero' : ∑ i, ∑ j, plucker d.data i j * entry X a j i = 0 := by
    rw [Finset.sum_comm,← neg_eq_zero,← Finset.sum_neg_distrib]
    refine Eq.trans (Finset.sum_congr rfl ?_) zero
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold plucker
    ring
  unfold obstruction
  apply (show ∀ x y : Bool, x = y → (x ^^ y) = false from by decide)
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,Prod.forall,mem_pairs]
  constructor
  · intro h i j hij
    exact (comparison hx hr a i j (h i j hij)).2
      (rigid d _ zero (fun u v hv => (comparison hx hr _ _ _ (h u v hv)).1) i j hij)
  · intro h i j hij
    exact (comparison hx hr a j i (h i j hij)).2
      (rigid d (fun u v => entry X a v u) zero'
        (fun u v hv => (comparison hx hr _ _ _ (h u v hv)).1) i j hij)

theorem survives (hx : Valid X) (hr : Realizes X q) (d : OrderedGaleData f X) :
    ruledOut q = false :=
  List.any_eq_false.mpr fun a _ => by simp only [no_obstruction hx hr d a,Bool.false_eq_true,not_false_eq_true]

end

end FivePointMonotone.Solutions.Main.Balance
