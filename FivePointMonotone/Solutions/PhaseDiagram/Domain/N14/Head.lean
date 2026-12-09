import FivePointMonotone.Solutions.PhaseDiagram.Domain.N14.Grid

/-!
# The sign of β and the first 24 powers

On the equal-energy curve the Gaussian coefficient of the test may be
chosen freely. We choose it to reduce the variation of the combined test
on the surrounding rectangle. Only orders 1, 5 and 10 need four b intervals.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N14
open FivePointMonotone.PhaseDiagram.Domain Set Fixed

private def columns : List Span := [mid 0 22000,mid 22000 44000]

private def bands (n : ℕ) : List Span :=
  if n = 1 ∨ n = 5 ∨ n = 10 then
    [mid 345000 383750,mid 383750 422500,mid 422500 461250,mid 461250 500000]
  else [mid 345000 422500,mid 422500 500000]

/-- Multipliers in units of 10⁻⁴. For n ≥ 11 use (n-7)²/16 + 2/5. -/
private def mult (n : ℕ) : ℤ :=
  match n with
  | 1 => 3670
  | 2 | 3 => 20000
  | 4 => 15000
  | 5 => -10100
  | 6 => -3000
  | 7 | 8 => 0
  | 9 => -6500
  | 10 => 10000
  | _ => 625*((n:ℤ)-7)^2 + 4000

private def signBox (n : ℕ) : Box := if 5 ≤ n ∧ n ≤ 9 then -1 else 1

private def headBox (n : ℕ) : Weights Box :=
  let t : Box := ⟨mult n * 10^22,mult n * 10^22,true⟩
  ⟨lBox, t, signBox n * Box.lit n * kernelBox n sBox / denBox sBox lBox, -signBox n, 0⟩

private def passed (n : ℕ) : Bool :=
  covers 44000 0 columns && covers 500000 345000 (bands n) &&
    columns.all fun a => (bands n).all fun b => verify n (headBox n) a b

set_option maxHeartbeats 8000000 in
private theorem checked : ((List.range 24).all fun i => passed (i+1)) = true := by decide +kernel

private theorem beta_checked :
    verify 0 ⟨lBox,0,1,0,0⟩ (mid 0 44000) (mid 345000 500000) = true := by decide +kernel

noncomputable section
variable {s l : ℝ} {p : Param}

lemma beta_pos (hs : Depth s) (hl : Exponent l) (ha : p.1 ∈ Icc (coord 0) (coord 44000))
    (hb : p.2 ∈ Icc (coord 345000) (coord 500000)) (he : diagonalGap l s p = 0) :
    0 < softBeta s l p := by
  have hd := (hold_den (hold_depth hs) (hold_expnt hl)).positive (by decide +kernel)
  have h := verify_sound (n := 0) (P := ⟨lBox,0,1,0,0⟩) (R := ⟨l,0,1,0,0⟩)
    (A := mid 0 44000) (B := mid 345000 500000)
    ⟨hold_expnt hl,Holds.zero,Holds.one,Holds.zero,Holds.zero⟩ hs ha hb beta_checked
  rw [test_eq 0 s l 0 1 0 0 p he, one_mul, zero_mul, zero_mul, add_zero, add_zero] at h
  rw [beta_eq]
  exact div_pos h hd

private def sign (n : ℕ) : ℝ := if 5 ≤ n ∧ n ≤ 9 then -1 else 1

private def weights (n : ℕ) (s l : ℝ) : Weights ℝ :=
  ⟨l, (mult n:ℝ)/10^4, sign n*n*momentKernel n (square s)/den s l, -sign n, 0⟩

private lemma enclosed (hs : Depth s) (hl : Exponent l) (n : ℕ) :
    Encloses (headBox n) (weights n s l) := by
  have h : Holds (signBox n) (sign n) := by
    unfold signBox sign
    split
    · exact Holds.one.neg
    · exact Holds.one
  have hS := hold_depth hs
  have hL := hold_expnt hl
  refine ⟨hL,?_,(((h.mul (Holds.num n)).mul (hold_kernel hS n)).div (hold_den hS hL)),
    h.neg,Holds.zero⟩
  intro _
  dsimp only [headBox,weights,S]
  push_cast
  constructor <;> apply le_of_eq <;> ring

lemma head (hs : Depth s) (hl : Exponent l) (ha : p.1 ∈ Icc (coord 0) (coord 44000))
    (hb : p.2 ∈ Icc (coord 345000) (coord 500000)) (he : diagonalGap l s p = 0)
    {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 24) :
    let c := momentAt n (square s) - momentAt n p + softBeta s l p * n * momentKernel n (square s)
    if 5 ≤ n ∧ n ≤ 9 then c < 0 else 0 < c := by
  have h := List.all_eq_true.mp checked (n-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hn] at h
  simp only [passed, Bool.and_eq_true] at h
  obtain ⟨a,ha',ha''⟩ := lookup h.1.1 ha
  obtain ⟨b,hb',hb''⟩ := lookup h.1.2 hb
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h.2 a ha') b hb'
  have ht := verify_sound (enclosed hs hl n) hs ha'' hb'' h'
  unfold weights at ht
  rw [test_eq n s l _ _ _ _ p he] at ht
  have e : 0 < sign n * (momentAt n (square s) - momentAt n p +
      softBeta s l p * n * momentKernel n (square s)) := by
    rw [beta_eq]
    convert ht using 1
    ring
  dsimp only
  split
  · rename_i hsign
    rwa [sign,ite_eq_left hsign,neg_one_mul,neg_pos] at e
  · rename_i hsign
    rwa [sign,ite_eq_right hsign,one_mul] at e

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N14
