import FivePointMonotone.Solutions.PhaseDiagram.Domain.N14.Parameters

/-!
# Closed interval covers

Both the range reduction and the moment checks use coordinates in millionths.
Each interval carries an expansion point. The checker verifies containment of
the point as well as coverage of the prescribed coordinate ranges.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N14
open Set Fixed

structure Span where
  lo : ℕ
  hi : ℕ
  center : ℕ

def mid (a b : ℕ) : Span := ⟨a,b,(a+b)/2⟩

def covers (hi : ℕ) : ℕ → List Span → Bool
  | _, [] => false
  | lo, a :: as => decide (a.lo ≤ lo) && (decide (hi ≤ a.hi) || covers hi a.hi as)

def grid (a b : ℕ) : Box := ⟨a*10^20, b*10^20,true⟩
def point (a : ℕ) := grid a a

def Span.good (a : Span) : Bool := decide (a.lo ≤ a.center ∧ a.center ≤ a.hi)

def verify (n : ℕ) (p : Weights Box) (a b : Span) : Bool :=
  a.good && b.good &&
    check n p sBox (grid a.lo a.hi) (grid b.lo b.hi) (point a.center) (point b.center)

noncomputable section

def coord (a : ℕ) : ℝ := (a:ℝ) / 10^6

def Span.range (a : Span) := Icc (coord a.lo) (coord a.hi)

lemma coord_mono {a b : ℕ} (h : a ≤ b) : coord a ≤ coord b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

lemma hold_grid {a b : ℕ} {x : ℝ} (h : x ∈ Icc (coord a) (coord b)) :
    Holds (grid a b) x := by
  unfold grid
  refine Holds.input _ _ h ?_ ?_ <;> unfold coord S <;> push_cast <;> apply le_of_eq <;> ring

lemma hold_point (a : ℕ) : Holds (point a) (coord a) := hold_grid ⟨le_rfl,le_rfl⟩

private lemma center_in {a : Span} (h : a.good = true) :
    Holds (grid a.lo a.hi) (coord a.center) := by
  simp only [Span.good, decide_eq_true_eq] at h
  exact hold_grid ⟨coord_mono h.1,coord_mono h.2⟩

lemma lookup {hi lo : ℕ} {x : ℝ} {xs : List Span} (h : covers hi lo xs = true)
    (hx : x ∈ Icc (coord lo) (coord hi)) : ∃ t ∈ xs, x ∈ t.range := by
  induction xs generalizing lo with
  | nil => simp [covers] at h
  | cons t ts ih =>
    simp only [covers, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases le_or_gt x (coord t.hi) with ht | ht
    · exact ⟨t,List.mem_cons_self,(coord_mono h.1).trans hx.1,ht⟩
    have h' := h.2.resolve_left fun e => ht.not_ge (hx.2.trans (coord_mono e))
    obtain ⟨u,hu,hx'⟩ := ih h' ⟨ht.le,hx.2⟩
    exact ⟨u,List.mem_cons_of_mem _ hu,hx'⟩

lemma verify_sound {n : ℕ} {P : Weights Box} {R : Weights ℝ} {s a b : ℝ} {A B : Span}
    (hP : Encloses P R) (hs : Depth s) (ha : a ∈ A.range) (hb : b ∈ B.range)
    (h : verify n P A B = true) : 0 < test n R s a b := by
  simp only [verify, Bool.and_eq_true] at h
  exact check_sound hP n (hold_depth hs) (hold_grid ha) (hold_grid hb)
    (hold_point A.center) (hold_point B.center) (center_in h.1.1) (center_in h.1.2) h.2

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N14
