import FivePointMonotone.Solutions.PhaseDiagram.Domain.N14.Grid

/-!
# Locating the equal-energy curve away from the diagonal

For b in [0.2,0.345] the Gaussian gap is strictly positive. On the
remaining intervals the gap exceeds a positive multiple of ab - 0.015.
The quadratic test eliminates a across its entire interval [0,0.151].
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N14
open FivePointMonotone.PhaseDiagram.Domain Set Fixed

private structure Row where
  lo : ℕ
  hi : ℕ
  center : ℕ
  multiplier : ℕ

private def rows : List Row :=
  [⟨200000,210000,112037,0⟩, ⟨210000,224000,103862,0⟩,
   ⟨224000,242000,93786,0⟩, ⟨242000,262000,82886,0⟩,
   ⟨262000,284000,72000,0⟩, ⟨284000,305000,61937,0⟩,
   ⟨305000,322000,53833,0⟩, ⟨322000,334000,48092,0⟩,
   ⟨334000,342000,44332,0⟩, ⟨342000,345000,42330,0⟩,
   ⟨345000,352000,43042,639183⟩, ⟨352000,358000,42254,1015047⟩,
   ⟨358000,364000,41551,1353943⟩, ⟨364000,371000,40816,1712619⟩,
   ⟨371000,380000,39947,2142381⟩, ⟨380000,392000,38860,2687652⟩,
   ⟨392000,410000,37406,3431567⟩, ⟨410000,438000,35377,4498178⟩,
   ⟨438000,480000,32680,5968111⟩, ⟨480000,500000,30612,7135756⟩]

private def Row.column (r : Row) : Span := ⟨0,151000,r.center⟩
private def Row.band (r : Row) : Span := mid r.lo r.hi

private def Row.accept (r : Row) : Bool :=
  decide (r.multiplier = 0 ∨ 345000 ≤ r.lo) &&
    verify 0 ⟨lBox,1,0,0,-point r.multiplier⟩ r.column r.band

private theorem covered : covers 500000 200000 (rows.map Row.band) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem accepted : rows.all Row.accept = true := by decide +kernel

lemma locate {s l : ℝ} {p : Param} (hs : Depth s) (hl : Exponent l) (hp : triangle p)
    (ha : p.1 < s) (hb : 1/5 ≤ p.2) (he : diagonalGap l s p = 0) :
    p.1 ∈ Icc (coord 0) (coord 44000) ∧ p.2 ∈ Icc (coord 345000) (coord 500000) ∧
      z p < 15/1000 := by
  have hB : p.2 ∈ Icc (coord 200000) (coord 500000) := by
    constructor <;> unfold coord <;> push_cast <;> linarith only [hb,hp.2.2]
  obtain ⟨b,hb',hb''⟩ := lookup covered hB
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb'
  have h := List.all_eq_true.mp accepted r hr
  simp only [Row.accept, Bool.and_eq_true, decide_eq_true_eq] at h
  have hA : p.1 ∈ r.column.range := by
    dsimp [Span.range, Row.column, coord]
    constructor <;> push_cast <;> linarith only [hp.1,ha,hs.2]
  have hrange := verify_sound (R := ⟨l,1,0,0,-coord r.multiplier⟩)
    ⟨hold_expnt hl, Holds.one, Holds.zero, Holds.zero, (hold_point r.multiplier).neg⟩
    hs hA hb'' h.2
  rw [test_eq 0 s l 1 0 0 _ p he, zero_mul, zero_mul, add_zero, zero_add] at hrange
  have hm : r.multiplier ≠ 0 := by
    intro hm
    simp [hm, coord] at hrange
  have hbl : coord 345000 ≤ p.2 := (coord_mono (h.1.resolve_left hm)).trans hb''.1
  have hz : z p < 15/1000 := by
    have hn : 0 ≤ coord r.multiplier := by unfold coord; positivity
    by_contra! hz
    exact hrange.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) (sub_nonneg.mpr hz))
  refine ⟨⟨hA.1,?_⟩,⟨hbl,hB.2⟩,hz⟩
  have hmul := mul_le_mul_of_nonneg_left hbl hp.1
  unfold coord at hmul ⊢
  unfold z at hz
  push_cast at hmul ⊢
  linarith only [hmul,hz]

end FivePointMonotone.Solutions.PhaseDiagram.Domain.N14
