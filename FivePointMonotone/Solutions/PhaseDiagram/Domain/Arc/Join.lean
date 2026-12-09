import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Chain
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.BoxesFacts
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.RootCurve
import Mathlib.Order.Monotone.Union

/-!
# From a checked list of ordinary charts to a single continuous root arc

Each right endpoint lies in the uniqueness window of the next chart.
We glue the two depth and exponent functions using their common values
at this endpoint. The sign test may vary between parts of the arc.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open FivePointMonotone.PhaseDiagram.Domain Fixed Set
noncomputable section

def Sound (test : Cell → Bool) : Prop :=
  ∀ c : Cell, test c = true → ∀ {a b l : ℝ}, Holds c.X a → Holds c.Y b → Holds c.Z l →
    Holds c.Q (boundaryBeta (a,b) l) → 0 < deriv (fun x => kernel x (a,b)) l →
    boundaryRoot (a,b) l → LocalArcSigns (a,b) l ∧ ExteriorArcSigns (a,b) l

private def good (a b l : ℝ) : Prop :=
  (0 < a ∧ a < b ∧ a+b < 1/2 ∧ a ≤ 151/1000 ∧ z (a,b) < 33/1000) ∧
    boundaryRoot (a,b) l ∧ LocalArcSigns (a,b) l ∧ ExteriorArcSigns (a,b) l

private def node (c : Cell) (a b l : ℝ) : Prop :=
  Inside (real c.a) (real c.b) (real c.l) (real c.u) (real c.d) (real c.v) a b l ∧
    ZeroAt a b l

private structure Piece (x y : ℝ) (A L : ℝ → ℝ) : Prop where
  le : x ≤ y
  depth : ContinuousOn A (Icc x y)
  exponent : ContinuousOn L (Icc x y)
  mono : StrictMonoOn L (Icc x y)
  valid : ∀ b ∈ Icc x y, good (A b) b (L b)

private def splice (y : ℝ) (A B : ℝ → ℝ) (b : ℝ) := if b ≤ y then A b else B b

private lemma Piece.join {x y w : ℝ} {A L B M : ℝ → ℝ} (h : Piece x y A L)
    (h' : Piece y w B M) (ha : A y = B y) (hl : L y = M y) :
    Piece x w (splice y A B) (splice y L M) := by
  have left (f g : ℝ → ℝ) : EqOn (splice y f g) f (Icc x y) :=
    fun _ hb => ite_eq_left hb.2
  have right {f g : ℝ → ℝ} (he : f y = g y) : EqOn (splice y f g) g (Icc y w) := by
    intro b hb
    rcases hb.1.eq_or_lt with rfl | hlt
    · exact (ite_eq_left le_rfl).trans he
    · exact ite_eq_right hlt.not_ge
  refine ⟨h.le.trans h'.le,?_,?_,?_,?_⟩
  · rw [← Icc_union_Icc_eq_Icc h.le h'.le]
    exact (h.depth.congr (left A B)).union_of_isClosed (h'.depth.congr (right ha))
      isClosed_Icc isClosed_Icc
  · rw [← Icc_union_Icc_eq_Icc h.le h'.le]
    exact (h.exponent.congr (left L M)).union_of_isClosed (h'.exponent.congr (right hl))
      isClosed_Icc isClosed_Icc
  · rw [← Icc_union_Icc_eq_Icc h.le h'.le]
    exact (h.mono.congr (left L M).symm).union (h'.mono.congr (right hl).symm)
      ⟨right_mem_Icc.mpr h.le,fun _ hi => hi.2⟩ ⟨left_mem_Icc.mpr h'.le,fun _ hi => hi.1⟩
  · intro b hb
    rw [← Icc_union_Icc_eq_Icc h.le h'.le] at hb
    rcases hb with hb | hb
    · rw [left A B hb,left L M hb]
      exact h.valid b hb
    · rw [right ha hb,right hl hb]
      exact h'.valid b hb

private lemma piece_of_cell {test : Cell → Bool} (hs : Sound test)
    {c : Cell} (hc : core c = true) (ht : test c = true) :
    ∃ A L : ℝ → ℝ, Piece c.left c.right A L ∧
      ∀ b ∈ Icc c.left c.right, node c (A b) b (L b) := by
  have hv := core_sound hc
  obtain ⟨A,L,hA,hL,hm,hr⟩ := hv.curve
  refine ⟨A,L,⟨?_,hA,hL,hm,?_⟩,hr⟩
  · unfold Cell.left Cell.right
    linarith only [hv.dp]
  · intro b hb
    obtain ⟨hi,hz⟩ := hr b hb
    obtain ⟨hp,hl,hk,hq⟩ := core_facts hc hi.fst hi.snd hi.last
    have hroot : boundaryRoot (A b,b) (L b) := by
      refine ⟨hl,?_,hz.2⟩
      simp only [kernel,ite_eq_right hp.2.1.ne]
      rw [show h (L b) (A b) - h (L b) b = 0 from hz.1,zero_div]
    exact ⟨hp,hroot,hs c ht (hold_span hi.fst) (hold_span hi.snd) (hold_span hi.last)
      hq hk hroot⟩

private lemma left_eq {c : Cell} {i : ℤ} (he : c.b-c.d = i) : c.left = real i := by
  subst i
  unfold Cell.left real
  push_cast
  ring

private lemma right_eq {c : Cell} {i : ℤ} (he : c.b+c.d = i) : c.right = real i := by
  subst i
  unfold Cell.right real
  push_cast
  ring

private lemma match_node {c e : Cell} (hc : core c = true) (he : core e = true)
    (h : link c e = true) {a l a' l' : ℝ}
    (hn : node c a c.right l) (hn' : node e a' e.left l') : a = a' ∧ l = l' := by
  simp only [link,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hx,hz⟩ := (core_sound hc).transfer (checkTransfer_sound h.2) hn.1 hn.2
  have hy : c.right = e.left := (right_eq h.1).trans (left_eq rfl).symm
  have h₀ := hn.2
  rw [hy] at h₀
  exact (core_sound he).unique ⟨hx,hn'.1.snd,hz⟩ hn'.1 h₀ hn'.2

private lemma chain {test : Cell → Bool} (hs : Sound test) {hi : ℤ}
    (cs : List Cell) (c : Cell)
    (ht : (c :: cs).getLast?.map (fun e => e.b+e.d) = some hi)
    (ha : (c :: cs).all (fun e => core e && test e) = true)
    (hl : links (c :: cs) = true) :
    ∃ A L : ℝ → ℝ, Piece c.left (real hi) A L ∧ node c (A c.left) c.left (L c.left) := by
  induction cs generalizing c with
  | nil =>
    simp only [List.getLast?_singleton,Option.map_some,Option.some.injEq] at ht
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at ha
    obtain ⟨A,L,hA,hn⟩ := piece_of_cell hs ha.1 ha.2
    rw [← right_eq ht]
    exact ⟨A,L,hA,hn _ (left_mem_Icc.mpr hA.le)⟩
  | cons e cs ih =>
    rw [List.all_cons,Bool.and_eq_true,Bool.and_eq_true] at ha
    rw [links,Bool.and_eq_true] at hl
    rw [List.getLast?_cons_cons] at ht
    obtain ⟨A,L,hA,hn⟩ := piece_of_cell hs ha.1.1 ha.1.2
    obtain ⟨B,M,hB,hm⟩ := ih e ht ha.2 hl.2
    have he := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha.2).1).1
    have hy : c.right = e.left := by
      have hej := of_decide_eq_true (Bool.and_eq_true_iff.mp hl.1).1
      exact (right_eq hej).trans (left_eq rfl).symm
    obtain ⟨hx,hz⟩ := match_node ha.1.1 he hl.1 (hn _ (right_mem_Icc.mpr hA.le)) hm
    rw [← hy] at hB hx hz
    refine ⟨_,_,hA.join hB hx hz,?_⟩
    simpa only [splice,ite_eq_left hA.le] using hn _ (left_mem_Icc.mpr hA.le)

theorem certified {test : Cell → Bool} (hs : Sound test) {lo hi : ℤ} {cs : List Cell}
    (h : checkChain test lo hi cs = true) (s : ℝ) :
    ∃ A L : ℝ → ℝ, CertifiedArc s (real lo) (real hi) A L := by
  cases cs with
  | nil => simp [checkChain] at h
  | cons c cs =>
    simp only [checkChain,Bool.and_eq_true,decide_eq_true_eq,List.head?_cons,Option.map_some,
      Option.some.injEq] at h
    obtain ⟨A,L,hp,_⟩ := chain hs cs c h.1.1.2 h.1.2 h.2
    rw [← left_eq h.1.1.1]
    exact ⟨A,L,hp.depth,hp.exponent,hp.mono,fun b hb _ _ => hp.valid b hb⟩

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
