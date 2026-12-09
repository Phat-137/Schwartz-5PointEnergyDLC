import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.RadialRoot

/-!
# Joint depth and exponent intervals for the radial branch

The endpoints below are integers in units of 1/100000. The checker
verifies adjacency, parameter ranges and both radial signs at each step.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N12
open FivePointMonotone.PhaseDiagram.Domain Set Fixed

structure Tile where
  a : ℕ
  b : ℕ
  u : ℕ
  v : ℕ

def tiles : List Tile :=
  [⟨15095,15145,684168,688671⟩, ⟨15145,15195,679705,684171⟩,
   ⟨15195,15245,675279,679708⟩, ⟨15245,15295,670888,675282⟩,
   ⟨15295,15345,666532,670891⟩, ⟨15345,15395,662211,666535⟩,
   ⟨15395,15445,657925,662214⟩, ⟨15445,15495,653672,657928⟩,
   ⟨15495,15545,649454,653675⟩, ⟨15545,15595,645268,649457⟩,
   ⟨15595,15645,641115,645271⟩, ⟨15645,15695,636995,641118⟩,
   ⟨15695,15745,632907,636998⟩, ⟨15745,15778,630226,632910⟩]

private def gridBox (a b : ℕ) : Box := ⟨a*10^21,b*10^21,true⟩
def Tile.SB (t : Tile) : Box := gridBox t.a t.b
def Tile.LB (t : Tile) : Box := gridBox t.u t.v

private def Tile.check (t : Tile) : Bool :=
  decide (15000 ≤ t.a ∧ t.b ≤ 16000 ∧ 620000 ≤ t.u ∧ t.u ≤ t.v ∧ t.v ≤ 700000) &&
    (radialBox (gridBox t.b t.b) (gridBox t.u t.u)).pos &&
    (radialBox (gridBox t.a t.a) (gridBox t.v t.v)).neg

private def covers (b : ℕ) : ℕ → List Tile → Bool
  | _, [] => false
  | a, t :: ts => decide (t.a ≤ a) && (decide (b ≤ t.b) || covers b t.b ts)

private theorem checked : tiles.all Tile.check = true := by decide +kernel
private theorem covered : covers 15778 15095 tiles = true := by decide +kernel

noncomputable section
private def value (a : ℕ) : ℝ := (a:ℝ)/100000

private lemma grid {a b : ℕ} {x : ℝ} (h : x ∈ Icc (value a) (value b)) :
    Holds (gridBox a b) x := by
  unfold gridBox
  refine Holds.input _ _ h ?_ ?_ <;> unfold value S <;> push_cast <;> apply le_of_eq <;> ring

private lemma point (a : ℕ) : Holds (gridBox a a) (value a) := grid ⟨le_rfl,le_rfl⟩

private lemma lookup {b : ℕ} (xs : List Tile) {s : ℝ} {a : ℕ} (h : covers b a xs = true)
    (hs : s ∈ Icc (value a) (value b)) : ∃ t ∈ xs, s ∈ Icc (value t.a) (value t.b) := by
  induction xs generalizing a with
  | nil => simp [covers] at h
  | cons t ts ih =>
    simp only [covers, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases le_or_gt s (value t.b) with ht | ht
    · exact ⟨t, List.mem_cons_self, (show value t.a ≤ value a from
        div_le_div_of_nonneg_right (Nat.cast_le.mpr h.1) (by norm_num)).trans hs.1, ht⟩
    have hc := h.2.resolve_left (fun h' => ht.not_ge (hs.2.trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr h') (by norm_num))))
    obtain ⟨u,hu,hmem⟩ := ih hc ⟨ht.le,hs.2⟩
    exact ⟨u,List.mem_cons_of_mem _ hu,hmem⟩

theorem cover {s l : ℝ} (hs : s ∈ Icc (15095/100000) (15778/100000)) (hl : 0 < l)
    (he : radial s l = 0) : ∃ T ∈ tiles, Holds T.SB s ∧ Holds T.LB l ∧ l ∈ Icc (-8) 8 := by
  obtain ⟨t, ht, hm⟩ := lookup tiles (s := s) covered (by norm_num [value] at hs ⊢; exact hs)
  have h := List.all_eq_true.mp checked t ht
  simp only [Tile.check, Bool.and_eq_true, decide_eq_true_eq] at h
  have h₁ := (hold_radial (point t.b) (point t.u)).positive h.1.2
  have h₂ := (hold_radial (point t.a) (point t.v)).negative h.2
  obtain ⟨ha,hb,hu,huv,hv⟩ := h.1.1
  have h₃ : 62/10 ≤ value t.u := by unfold value; linarith only [show (620000:ℝ) ≤ t.u by exact_mod_cast hu]
  have h₄ : value t.v ≤ 7 := by unfold value; linarith only [show (t.v:ℝ) ≤ 700000 by exact_mod_cast hv]
  have hroot := radial_root_bounds hm
    (by unfold value; linarith only [show (15000:ℝ) ≤ t.a by exact_mod_cast ha])
    (by unfold value; linarith only [show (t.b:ℝ) ≤ 16000 by exact_mod_cast hb])
    h₃ (div_le_div_of_nonneg_right (Nat.cast_le.mpr huv) (by norm_num)) h₄ hl he h₁ h₂
  exact ⟨t, ht, grid hm, grid hroot, by linarith only [hl], (hroot.2.trans h₄).trans (by norm_num)⟩

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N12
