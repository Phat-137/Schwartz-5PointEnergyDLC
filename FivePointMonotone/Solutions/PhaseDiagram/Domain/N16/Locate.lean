import FivePointMonotone.Solutions.PhaseDiagram.Domain.N16.Boxes
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N16.Near

/-!
# Exclusion up to the lower tip of the deletion set

A quadratic lower bound eliminates the first coordinate on its entire
interval. Each record gives a band for the second coordinate, followed
by a centre for Taylor expansion in both coordinates.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N16
open FivePointMonotone.PhaseDiagram.Domain Set Fixed

private structure Window where
  lo : ℕ
  hi : ℕ
  x : ℕ
  y : ℕ

private def windows : List Window :=
  [⟨2000000,2094000,1122503,2047000⟩,
   ⟨2094000,2188000,1057876,2141000⟩,
   ⟨2188000,2376000,967166,2282000⟩,
   ⟨2376000,2564000,856510,2470000⟩,
   ⟨2564000,2752000,756066,2658000⟩,
   ⟨2752000,2940000,664458,2846000⟩,
   ⟨2940000,3128000,580562,3034000⟩,
   ⟨3128000,3222000,522136,3175000⟩,
   ⟨3222000,3316000,485137,3269000⟩,
   ⟨3316000,3410000,449595,3363000⟩,
   ⟨3410000,3457000,423845,3433500⟩,
   ⟨3457000,3480500,411249,3468750⟩,
   ⟨3480500,3492250,405020,3486375⟩,
   ⟨3492250,3498125,401922,3495188⟩,
   ⟨3498125,3501063,400377,3499594⟩,
   ⟨3501063,3502532,399606,3501798⟩,
   ⟨3502532,3503266,399221,3502899⟩,
   ⟨3503266,3504000,398964,3503633⟩]

private def covers : ℕ → List Window → Bool
  | i, [] => decide (3504000 ≤ i)
  | i, w :: ws => decide (w.lo ≤ i) && covers w.hi ws

private def positiveQuad (f u v A B C Y : Box) : Bool :=
  A.pos && (2*f-u.pow 2/A + 2*(v-u*B/A)*Y + (C-B.pow 2/A)*sqRange Y).pos

private def Window.check (w : Window) : Bool :=
  let a := point w.x
  let b := point w.y
  let A := grid 0 1510000
  let B := grid w.lo w.hi
  decide (w.x ≤ 1510000 ∧ w.lo ≤ w.y ∧ w.y ≤ w.hi) &&
    positiveQuad (gapBox a b) (gradBox a b) (gradBox b a)
      (pureBox A B) (mixedBox A B) (pureBox B A) (B-b)

private theorem covered : covers 2000000 windows = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem checked : windows.all Window.check = true := by decide +kernel

private lemma lookup {lo : ℕ} {b : ℝ} {ws : List Window} (hc : covers lo ws = true)
    (hb : b ∈ Icc (coord lo) (coord 3504000)) (hne : lo < 3504000) :
    ∃ w ∈ ws, b ∈ Icc (coord w.lo) (coord w.hi) := by
  induction ws generalizing lo with
  | nil =>
    simp only [covers, decide_eq_true_eq] at hc
    exact (hne.not_ge hc).elim
  | cons w ws ih =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases le_or_gt b (coord w.hi) with h | h
    · exact ⟨w,List.mem_cons_self,(coord_mono hc.1).trans hb.1,h⟩
    have hw : w.hi < 3504000 := lt_of_not_ge fun he => h.not_ge (hb.2.trans (coord_mono he))
    obtain ⟨v,hv,hv'⟩ := ih hc.2 ⟨h.le,hb.2⟩ hw
    exact ⟨v,List.mem_cons_of_mem _ hv,hv'⟩

private lemma positiveQuad_sound {f u v A B C Y : Box} {f' u' v' a b c y : ℝ} (x : ℝ)
    (hf : Holds f f') (hu : Holds u u') (hv : Holds v v')
    (ha : Holds A a) (hb : Holds B b) (hc : Holds C c) (hy : Holds Y y)
    (h : positiveQuad f u v A B C Y = true) : 0 < quad f' u' v' a b c x y := by
  simp only [positiveQuad, Bool.and_eq_true] at h
  apply quad_pos (ha.positive h.1)
  exact ((((Holds.two.mul hf).sub ((hu.pow 2).div ha)).add
    ((Holds.two.mul (hv.sub ((hu.mul hb).div ha))).mul hy)).add
      ((hc.sub ((hb.pow 2).div ha)).mul (hold_sqRange hy))).positive h.2

private lemma Window.sound {s l a b : ℝ} {w : Window}
    (hs : Depth s) (hl : Exponent l) (hw : w.check = true)
    (ha : a ∈ Icc (coord 0) (coord 1510000)) (hb : b ∈ Icc (coord w.lo) (coord w.hi)) :
    0 < diagonalGap l s (a,b) := by
  simp only [Window.check, Bool.and_eq_true, decide_eq_true_eq] at hw
  have hx : coord w.x ∈ Icc (coord 0) (coord 1510000) :=
    ⟨coord_mono (Nat.zero_le _),coord_mono hw.1.1⟩
  have hy : coord w.y ∈ Icc (coord w.lo) (coord w.hi) :=
    ⟨coord_mono hw.1.2.1,coord_mono hw.1.2.2⟩
  obtain ⟨r,hr,he⟩ := taylor s l (coord w.x) (coord w.y) (a-coord w.x) (b-coord w.y)
  rw [add_sub_cancel,add_sub_cancel] at he
  have hA := hold_grid (in_segment hx ha (Ioo_subset_Icc_self hr))
  have hB := hold_grid (in_segment hy hb (Ioo_subset_Icc_self hr))
  have X := hold_point w.x
  have Y := hold_point w.y
  have ht := positiveQuad_sound (a-coord w.x) (hold_gap hs hl X Y) (hold_grad hl X Y)
    (hold_grad hl Y X) (hold_pure hl hA hB) (hold_mixed hl hA hB) (hold_pure hl hB hA)
    ((hold_grid hb).sub Y) hw.2
  rw [← he] at ht
  exact pos_of_mul_pos_right ht (by norm_num)

theorem locate {s : ℝ} {L : ℝ → ℝ} {p : Param}
    (hs : Depth s) (hL : softDiagonalProfile L) (hl : Exponent (L s))
    (hp : p ∈ softDeletion L s) : coord 3504000 < p.2 := by
  obtain ⟨ht,hz,hg⟩ := hp
  have h : s ∈ Ioc (0:ℝ) (158/1000) := by
    constructor <;> linarith only [hs.1,hs.2]
  have hB := near hs hl (radial_pos hs hl) (hL.2 s h).2.1 ht hz hg.le
  have hA : p.1 ∈ Icc (coord 0) (coord 1510000) := by
    constructor
    · simpa [coord] using ht.1
    have ha : p.1 < s := by
      by_contra! hh
      exact hz.not_ge (by rw [sq]; exact mul_le_mul hh (hh.trans ht.2.1) h.1.le ht.1)
    unfold coord
    push_cast
    linarith only [ha,hs.2]
  by_contra! hh
  have hb : coord 2000000 ≤ p.2 := by norm_num [coord]; linarith only [hB]
  obtain ⟨w,hw,hw'⟩ := lookup covered ⟨hb,hh⟩ (by decide)
  exact hg.not_ge (Window.sound hs hl (List.all_eq_true.mp checked w hw) hA hw').le

end FivePointMonotone.Solutions.PhaseDiagram.Domain.N16
