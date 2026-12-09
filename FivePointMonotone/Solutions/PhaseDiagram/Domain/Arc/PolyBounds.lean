import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.PolyCheck
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Polys

/-!
# Positivity of the initial differences on the transformed domain

Two boxes contain the relevant region. A node records an axis and a cut.
Both children include the cut, so the interval checks on the leaves
certify every point of the parent, including its boundary.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open Set

private inductive Cuts
  | leaf
  | x (m : ℤ) (left right : Cuts)
  | y (m : ℤ) (left right : Cuts)
  | w (m : ℤ) (left right : Cuts)

private def check (p : Table) (x0 x1 y0 y1 w0 w1 : ℤ) : Cuts → Bool
  | .leaf => polyCheck p x0 x1 y0 y1 w0 w1
  | .x m l r => check p x0 m y0 y1 w0 w1 l && check p m x1 y0 y1 w0 w1 r
  | .y m l r => check p x0 x1 y0 m w0 w1 l && check p x0 x1 m y1 w0 w1 r
  | .w m l r => check p x0 x1 y0 y1 w0 m l && check p x0 x1 y0 y1 m w1 r

private theorem positive {p : Table} {x0 x1 y0 y1 w0 w1 : ℤ} {x y w : ℝ} {t : Cuts}
    (h : check p x0 x1 y0 y1 w0 w1 t = true)
    (hx : x ∈ Icc (x0:ℝ) x1) (hy : y ∈ Icc (y0:ℝ) y1) (hw : w ∈ Icc (w0:ℝ) w1) :
    0 < poly p x y w := by
  induction t generalizing x0 x1 y0 y1 w0 w1 with
  | leaf => exact polyCheck_sound h hx hy hw
  | x m _ _ L R =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rcases le_total x (m:ℝ) with e | e
    · exact L hl ⟨hx.1,e⟩ hy hw
    · exact R hr ⟨e,hx.2⟩ hy hw
  | y m _ _ L R =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rcases le_total y (m:ℝ) with e | e
    · exact L hl hx ⟨hy.1,e⟩ hw
    · exact R hr hx ⟨e,hy.2⟩ hw
  | w m _ _ L R =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rcases le_total w (m:ℝ) with e | e
    · exact L hl hx hy ⟨hw.1,e⟩
    · exact R hr hx hy ⟨e,hw.2⟩

private theorem both {p : Table} (t : Cuts)
    (h₁ : check p 0 80 (-80) 60 (-8) 12 t = true)
    (h₂ : polyCheck p 8 80 60 90 (-8) 12 = true)
    {x y w : ℝ} (hx : x ∈ Icc (0:ℝ) 80) (hy : y ∈ Icc (-80:ℝ) 90)
    (hw : w ∈ Icc (-8:ℝ) 12) (hx' : y ≤ 60 ∨ 8 ≤ x) : 0 < poly p x y w := by
  rcases le_or_gt y 60 with he | he
  · exact positive h₁ (by norm_num; exact hx) (by norm_num; exact ⟨hy.1,he⟩)
      (by norm_num; exact hw)
  · exact polyCheck_sound h₂ (by norm_num; exact ⟨hx'.resolve_left he.not_ge,hx.2⟩)
      (by norm_num; exact ⟨he.le,hy.2⟩) (by norm_num; exact hw)

variable {x y w : ℝ} (hx : x ∈ Icc (0:ℝ) 80) (hy : y ∈ Icc (-80:ℝ) 90)
  (hw : w ∈ Icc (-8:ℝ) 12) (hx' : y ≤ 60 ∨ 8 ≤ x)
include hx hy hw hx'

theorem poly0_pos : 0 < poly p0 x y w :=
  both .leaf
    (by decide +kernel) (by decide +kernel) hx hy hw hx'

theorem poly1_pos : 0 < poly p1 x y w :=
  both .leaf
    (by decide +kernel) (by decide +kernel) hx hy hw hx'

theorem poly2_pos : 0 < poly p2 x y w :=
  both (.x 40 .leaf (.y (-10) .leaf .leaf))
    (by decide +kernel) (by decide +kernel) hx hy hw hx'

theorem poly3_pos : 0 < poly p3 x y w :=
  both (.x 40
       (.y (-10) .leaf .leaf)
       (.y (-10)
         (.x 60 .leaf (.y (-45) (.x 70 .leaf .leaf) .leaf))
         (.y 25 .leaf .leaf)))
    (by decide +kernel) (by decide +kernel) hx hy hw hx'

theorem poly4_pos : 0 < poly p4 x y w :=
  both (.y (-10)
       (.x 40
         (.x 20 .leaf .leaf)
         (.y (-45)
           (.x 60 (.y (-63) .leaf .leaf) (.y (-63) (.x 70 .leaf .leaf) .leaf))
           (.x 60 .leaf .leaf)))
       (.x 40 (.y 25 .leaf .leaf) (.y 25 .leaf .leaf)))
    (by decide +kernel) (by decide +kernel) hx hy hw hx'

theorem poly5_pos : 0 < poly p5 x y w :=
  both (.y (-10)
       (.x 40
         (.x 20 .leaf .leaf)
         (.y (-45) (.x 60 .leaf (.y (-63) .leaf .leaf)) .leaf))
       (.y 25 .leaf .leaf))
    (by decide +kernel) (by decide +kernel) hx hy hw hx'

theorem poly6_pos : 0 < poly p6 x y w :=
  both (.y (-10)
       (.y (-45)
         (.y (-63)
           (.x 40
             (.w 2 (.y (-72) (.x 20 (.w (-3) .leaf .leaf) .leaf) .leaf) .leaf)
             .leaf)
           .leaf)
         .leaf)
       .leaf)
    (by decide +kernel) (by decide +kernel) hx hy hw hx'

theorem poly7_pos : 0 < poly p7 x y w :=
  both .leaf
    (by decide +kernel) (by decide +kernel) hx hy hw hx'

end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
