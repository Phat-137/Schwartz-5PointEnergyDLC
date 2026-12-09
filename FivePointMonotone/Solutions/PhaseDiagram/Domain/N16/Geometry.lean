import FivePointMonotone.Solutions.PhaseDiagram.Domain.N16.Rows
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N16.Area

/-!
# From edge signs to two-sided set inclusions

The sublevel set of a convex function of a is an interval. At each b
the two interior test points lie in this interval. The two exterior
test points (or the nonnegative axis) bound it on either side.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N16
open FivePointMonotone.PhaseDiagram.Domain Set

structure Verified (r : Row) : Prop where
  begin_le : 3504050 ≤ r.band.start
  increasing : r.band.start < r.band.stop
  end_le : r.band.stop ≤ 5000000
  small : r.innerRight.start ≤ 440000 ∧ r.innerRight.stop ≤ 440000
  left : r.left.below r.innerLeft
  middle : r.innerLeft.below r.innerRight
  right : r.innerRight.below r.right
  positiveLeft : (r.left.start = 0 ∧ r.left.stop = 0) ∨ (r.left.test r.band).pos = true
  negativeLeft : (r.innerLeft.test r.band).neg = true
  negativeRight : (r.innerRight.test r.band).neg = true
  positiveRight : (r.right.test r.band).pos = true

lemma verified {r : Row} (hr : r.valid = true) : Verified r := by
  simp only [Row.valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨a,b,c,d⟩,⟨e,f,g⟩⟩,h⟩,i⟩,j⟩,k⟩ := hr
  exact ⟨a,b,c,d,e,f,g,h,i,j,k⟩

noncomputable section

def portion (H : Set Param) (i j : ℕ) := {p | p ∈ H ∧ p.2 ∈ Ioc (coord i) (coord j)}

def polygon (v u w : Edge) := trap (coord v.start) (coord v.stop)
  (coord u.start) (coord u.stop) (coord w.start) (coord w.stop)

def interp (u v : Edge) (b : ℝ) := u.path ((b-coord v.start)/(coord v.stop-coord v.start))

variable {s : ℝ} {L : ℝ → ℝ} {r : Row} {b : ℝ}

private lemma negative {u v : Edge} {t : ℝ} (hs : Depth s) (hl : Exponent (L s))
    (ht : t ∈ Icc (0:ℝ) 1) (hb : v.path t = b)
    (h : (u.test v).neg = true) : diagonalGap (L s) s (u.path t,b) < 0 := by
  have h' := (u.hold_test v hs hl ht).negative h
  rw [hb] at h'
  linarith only [h']

private lemma positive {u v : Edge} {t : ℝ} (hs : Depth s) (hl : Exponent (L s))
    (ht : t ∈ Icc (0:ℝ) 1) (hb : v.path t = b)
    (h : (u.test v).pos = true) : 0 < diagonalGap (L s) s (u.path t,b) := by
  have h' := (u.hold_test v hs hl ht).positive h
  rw [hb] at h'
  linarith only [h']

private lemma section_bounds (hs : Depth s) (hl : Exponent (L s)) (hr : Verified r)
    (hb : b ∈ Ioc (coord r.band.start) (coord r.band.stop)) :
    (∀ a ∈ Icc (interp r.innerLeft r.band b) (interp r.innerRight r.band b),
      (a,b) ∈ softDeletion L s) ∧
    (∀ a, (a,b) ∈ softDeletion L s →
      a ∈ Icc (interp r.left r.band b) (interp r.right r.band b)) := by
  let t := (b-coord r.band.start)/(coord r.band.stop-coord r.band.start)
  have hpos := sub_pos.mpr (coord_strict hr.increasing)
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hb.1.le) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub hb.2 le_rfl)⟩
  have he : r.band.path t = b := by
    dsimp only [Edge.path,Edge.delta,t]
    rw [div_mul_cancel₀ _ hpos.ne',add_sub_cancel]
  have hx := negative hs hl ht he hr.negativeLeft
  have hy := negative hs hl ht he hr.negativeRight
  have hL : 0 < L s := by linarith only [hl.1]
  constructor
  · intro a ha
    change a ∈ Icc (r.innerLeft.path t) (r.innerRight.path t) at ha
    have ha₀ := (r.innerLeft.path_nn ht).trans ha.1
    have ha₁ := ha.2.trans (Edge.path_le hr.small ht)
    have hb₀ := (coord_mono hr.begin_le).trans hb.1.le
    have hb₁ := hb.2.trans (coord_mono hr.end_le)
    have hb' : b ≤ 1/2 := by norm_num [coord] at hb₁; linarith only [hb₁]
    have ha' : a ≤ 44/1000 := by norm_num [coord] at ha₁; linarith only [ha₁]
    have hab : a ≤ b := by norm_num [coord] at hb₀; linarith only [ha',hb₀]
    have hz : a*b < s^2 := by
      have h₁ := mul_le_mul ha' hb' (ha₀.trans hab) (by norm_num)
      have h₂ : 15/100 ≤ s := by linarith only [hs.1]
      nlinarith only [h₁,pow_le_pow_left₀ (by norm_num) h₂ 2]
    exact ⟨⟨ha₀,hab,hb'⟩,hz,between hL (r.innerLeft.path_nn ht) hx hy ha⟩
  · rintro a ⟨hp,_,hg⟩
    change a ∈ Icc (r.left.path t) (r.right.path t)
    constructor
    · rcases hr.positiveLeft with h0 | h
      · simpa [Edge.path,Edge.delta,h0.1,h0.2,coord] using (show 0 ≤ a from hp.1)
      by_contra! hlt
      exact (positive hs hl ht he h).not_ge
        (between hL hp.1 hg hx ⟨hlt.le,Edge.path_mono hr.left ht⟩).le
    · by_contra! hlt
      exact (positive hs hl ht he hr.positiveRight).not_ge
        (between hL (r.innerRight.path_nn ht) hy hg ⟨Edge.path_mono hr.right ht,hlt.le⟩).le

theorem sandwich (hs : Depth s) (hl : Exponent (L s)) (hr : Verified r) :
    polygon r.band r.innerLeft r.innerRight ⊆ portion (softDeletion L s) r.band.start r.band.stop ∧
    portion (softDeletion L s) r.band.start r.band.stop ⊆ polygon r.band r.left r.right := by
  constructor
  · rintro ⟨a,b⟩ ⟨hb,ha⟩
    exact ⟨(section_bounds hs hl hr hb).1 a ha,hb⟩
  · rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact ⟨hb,(section_bounds hs hl hr hb).2 a ha⟩

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N16
