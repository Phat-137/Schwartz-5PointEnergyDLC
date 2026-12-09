import FivePointMonotone.Solutions.PhaseDiagram.Domain.N13.Expansion
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.RadialCover

/-!
# Checks for the separated second differences

The depth of each competitor is varied independently. Only the upper depth
requires subdivision near 1/2. The product remainder has a single interval.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N13
open FivePointMonotone.PhaseDiagram.Domain Fixed N12 Set

structure Checks (s l : ℝ) : Prop where
  den : 71/100 < 2*D s l
  qlow : 4*Q s l (14/5) < -(239/100)
  qhigh : Q s l (13/4) + H s l < 0
  product : ∀ d ∈ Icc (0:ℝ) (25/1000),
    0 < B s l (14/5) d ∧ B s l (13/4) d < 0 ∧ quad 1 0 d < 52/100
  left : ∀ a ∈ Icc (0:ℝ) s, A s l (13/4) a < 4*Q s l (13/4) + 2*H s l ∧
    345/100 < M s a
  both : ∀ t ∈ Icc (0:ℝ) (1/2), -(176/100) < A s l (14/5) t ∧
    A s l (13/4) t < Q s l (13/4) - H s l ∧ 19/10 < M s t
  neg : 0 < radial s (-1) ∧ 2*Real.exp s/s - 4*Real.exp (1-2*s^2) < 504/100

private def zBox (s l : Box) : Box := (l*(s.pow 2-1)).exp
private def dBox (s l : Box) : Box := 2*l*s*((s+s.pow 2)+(s+2*s.pow 2-1)*zBox s l)
private def hBox (s l : Box) : Box := dBox s l / (1-4*s)
private def qBox (s l c : Box) : Box := 1+l*s*(1+s)-c
private def aBox (s l c t : Box) : Box :=
  let y := l*(2*s.pow 2-1)+l*s-c
  4*(l*s)*(1+zBox s l)*quadBox (-c) 1 (l*(s-t)) +
    zBox s l*(2*(1+y)+4*l*(t+s).pow 2*quadBox y 1 (2*l*(t.pow 2-s.pow 2)))
private def bBox (s l c d : Box) : Box := quadBox (qBox s l c-1) 1 (-l*d)
private def mBox (s t : Box) : Box :=
  -2*s.exp*quadBox 1 0 (t-s) +
    (1-2*s.pow 2).exp*(2-4*(t+s).pow 2*quadBox 1 0 (-2*(t.pow 2-s.pow 2)))

private def grid (a b : ℕ) : Box := ⟨a*10^23,b*10^23,true⟩
private def productBox := grid 0 25
private def leftBox := grid 0 158
private def cuts : List ℕ := [160,200,235,270,310,360,400,430,450,465,475,483,490,495,500]

private def allParts (test : Box → Bool) : ℕ → List ℕ → Bool
  | a, [] => decide (500 ≤ a)
  | a, b::xs => test (grid a b) && allParts test b xs

private def testDepth (s l t : Box) : Bool :=
  ((-((176:Box)/100)).lt (aBox s l (14/5) t)) &&
    (aBox s l (13/4) t).lt (qBox s l (13/4)-hBox s l) &&
    ((19:Box)/10).lt (mBox s t)

def testTile (t : Tile) : Bool :=
  let s := t.SB
  let l := t.LB
  ((71:Box)/100).lt (2*dBox s l) &&
    (4*qBox s l (14/5)).lt (-(239/100)) &&
    (qBox s l (13/4) + hBox s l).neg &&
    (bBox s l (14/5) productBox).pos &&
    (bBox s l (13/4) productBox).neg &&
    (quadBox 1 0 productBox).lt (52/100) &&
    (aBox s l (13/4) leftBox).lt (4*qBox s l (13/4) + 2*hBox s l) &&
    ((345:Box)/100).lt (mBox s leftBox) &&
    (radialBox s (-1)).pos &&
    (2*s.exp/s-4*(1-2*s.pow 2).exp).lt (504/100) &&
    allParts (testDepth s l) 0 cuts

noncomputable section
variable {s l x c y : ℝ} {a b t f u : Box}

private lemma four : Holds 4 4 := by change Holds (Box.lit 4) _; simpa using Holds.num 4

private lemma frac (n d : ℕ) : Holds (Box.lit n / Box.lit d) ((n:ℝ)/d) :=
  (Holds.num n).div (Holds.num d)

private lemma low : Holds (14/5) (14/5) := by
  change Holds (Box.lit 14 / Box.lit 5) _
  simpa using frac 14 5

private lemma high : Holds (13/4) (13/4) := by
  change Holds (Box.lit 13 / Box.lit 4) _
  simpa using frac 13 4

private lemma hZ (hs : Holds a s) (hl : Holds b l) : Holds (zBox a b) (Z s l) :=
  (hl.mul ((hs.pow 2).sub Holds.one)).exp

private lemma hD (hs : Holds a s) (hl : Holds b l) : Holds (dBox a b) (D s l) :=
  ((Holds.two.mul hl).mul hs).mul ((hs.add (hs.pow 2)).add
    (((hs.add (Holds.two.mul (hs.pow 2))).sub Holds.one).mul (hZ hs hl)))

private lemma hH (hs : Holds a s) (hl : Holds b l) : Holds (hBox a b) (H s l) :=
  (hD hs hl).div (Holds.one.sub (four.mul hs))

private lemma hQ (hs : Holds a s) (hl : Holds b l) (hc : Holds f c) :
    Holds (qBox a b f) (Q s l c) :=
  (Holds.one.add ((hl.mul hs).mul (Holds.one.add hs))).sub hc

private lemma size_mul (hl : l ∈ Icc (-8:ℝ) 8) (hx : |x| ≤ 1/2) : |l*x| ≤ 4 := by
  rw [abs_mul]
  exact (mul_le_mul (abs_le.mpr hl) hx (abs_nonneg _) (by norm_num)).trans (by norm_num)

private lemma arg_bounds (hs : s ∈ Icc (0:ℝ) (1/2)) (hx : x ∈ Icc (0:ℝ) (1/2)) :
    |s-x| ≤ 1/2 ∧ |2*(x^2-s^2)| ≤ 1/2 := by
  have hs' := pow_le_pow_left₀ hs.1 hs.2 2
  have hx' := pow_le_pow_left₀ hx.1 hx.2 2
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [hs.1,hs.2,hx.1,hx.2,hs',hx',sq_nonneg x,sq_nonneg s]

private lemma hA (hs : Holds a s) (hl : Holds b l) (hc : Holds f c) (hx : Holds t x)
    (hs' : s ∈ Icc (0:ℝ) (1/2)) (hx' : x ∈ Icc (0:ℝ) (1/2))
    (hl' : l ∈ Icc (-8:ℝ) 8) : Holds (aBox a b f t) (A s l c x) := by
  obtain ⟨h₁,h₂⟩ := arg_bounds hs' hx'
  have hy := ((hl.mul ((Holds.two.mul (hs.pow 2)).sub Holds.one)).add (hl.mul hs)).sub hc
  have hq := hold_quad hc.neg Holds.one (hl.mul (hs.sub hx)) (size_mul hl' h₁)
  have hr := hold_quad hy Holds.one ((Holds.two.mul hl).mul ((hx.pow 2).sub (hs.pow 2)))
    (by rw [mul_comm 2 l, mul_assoc]; exact size_mul hl' h₂)
  exact (((four.mul (hl.mul hs)).mul (Holds.one.add (hZ hs hl))).mul hq).add
    ((hZ hs hl).mul ((Holds.two.mul (Holds.one.add hy)).add
      (((four.mul hl).mul ((hx.add hs).pow 2)).mul hr)))

private lemma hM (hs : Holds a s) (hx : Holds t x)
    (hs' : s ∈ Icc (0:ℝ) (1/2)) (hx' : x ∈ Icc (0:ℝ) (1/2)) : Holds (mBox a t) (M s x) := by
  obtain ⟨h₁,h₂⟩ := arg_bounds hs' hx'
  have hq := hold_quad Holds.one Holds.zero (hx.sub hs)
    (by rw [abs_sub_comm]; exact h₁.trans (by norm_num))
  have hr := hold_quad Holds.one Holds.zero (Holds.two.neg.mul ((hx.pow 2).sub (hs.pow 2)))
    (by rw [neg_mul,abs_neg]; exact h₂.trans (by norm_num))
  exact ((Holds.two.neg.mul hs.exp).mul hq).add
    ((Holds.one.sub (Holds.two.mul (hs.pow 2))).exp.mul
      (Holds.two.sub ((four.mul ((hx.add hs).pow 2)).mul hr)))

private lemma hB (hs : Holds a s) (hl : Holds b l) (hc : Holds f c) (hx : Holds t x)
    (hl' : l ∈ Icc (-8:ℝ) 8) (hx' : x ∈ Icc (0:ℝ) (25/1000)) :
    Holds (bBox a b f t) (B s l c x) :=
  hold_quad ((hQ hs hl hc).sub Holds.one) Holds.one (hl.neg.mul hx)
    (by rw [neg_mul, abs_neg]; exact size_mul hl' (by rw [abs_of_nonneg hx'.1]; linarith only [hx'.2]))

private lemma grid_at {m n : ℕ} (hx : x ∈ Icc ((m:ℝ)/1000) ((n:ℝ)/1000)) :
    Holds (grid m n) x := by
  unfold grid
  refine Holds.input _ _ hx ?_ ?_ <;> unfold S <;> push_cast <;> apply le_of_eq <;> ring

private lemma find_part (test : Box → Bool) (ns : List ℕ) {m : ℕ}
    (ht : allParts test m ns = true) (hx : x ∈ Icc ((m:ℝ)/1000) (1/2)) (hm : x ≠ (m:ℝ)/1000) :
    ∃ t, Holds t x ∧ test t = true := by
  induction ns generalizing m with
  | nil =>
    have h : (500:ℝ) ≤ m := by exact_mod_cast (of_decide_eq_true ht : 500 ≤ m)
    exact (hm (by linarith only [hx.1,hx.2,h])).elim
  | cons n ns ih =>
    obtain ⟨ht,hn⟩ := Bool.and_eq_true_iff.mp ht
    rcases le_or_gt x ((n:ℝ)/1000) with he | he
    · exact ⟨_, grid_at ⟨hx.1,he⟩, ht⟩
    exact ih hn ⟨he.le,hx.2⟩ he.ne'

private lemma select_part (test : Box → Bool) (ht : allParts test 0 cuts = true)
    (hx : x ∈ Icc (0:ℝ) (1/2)) : ∃ t, Holds t x ∧ test t = true := by
  rcases hx.1.eq_or_lt with h | h
  · subst x
    exact ⟨grid 0 160, grid_at (by norm_num), (Bool.and_eq_true_iff.mp ht).1⟩
  exact find_part test cuts ht (by simpa using hx) (by simpa using h.ne')

private lemma ok_depth (hs : Holds a s) (hl : Holds b l) (hx : Holds t x)
    (hs' : s ∈ Icc (0:ℝ) (1/2)) (hl' : l ∈ Icc (-8:ℝ) 8) (hx' : x ∈ Icc (0:ℝ) (1/2))
    (ho : testDepth a b t = true) :
    -(176/100) < A s l (14/5) x ∧ A s l (13/4) x < Q s l (13/4) - H s l ∧
      19/10 < M s x := by
  simp only [testDepth, Bool.and_eq_true] at ho
  refine ⟨?_,(hA hs hl high hx hs' hx' hl').lt ((hQ hs hl high).sub (hH hs hl)) ho.1.2,?_⟩
  · simpa using (frac 176 100).neg.lt (hA hs hl low hx hs' hx' hl') ho.1.1
  · simpa using (frac 19 10).lt (hM hs hx hs' hx') ho.2

theorem checks_of_tests (checked : tiles.all testTile = true)
    (hs : s ∈ Icc (15095/100000) (15778/100000)) (hl : 0 < l) (he : radial s l = 0) :
    Checks s l := by
  obtain ⟨T,hT,hS,hL,hl'⟩ := cover hs hl he
  have ho := List.all_eq_true.mp checked T hT
  simp only [testTile, Bool.and_eq_true] at ho
  rcases ho with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd,hq⟩,hr⟩,hb⟩,hc⟩,hu⟩,ha⟩,hm⟩,hn⟩,hv⟩,ht⟩
  have hs' : s ∈ Icc (0:ℝ) (1/2) := by constructor <;> linarith only [hs.1,hs.2]
  refine ⟨?_,?_,((hQ hS hL high).add (hH hS hL)).negative hr,?_,?_,?_,?_⟩
  · simpa using (frac 71 100).lt (Holds.two.mul (hD hS hL)) hd
  · simpa using (four.mul (hQ hS hL low)).lt (frac 239 100).neg hq
  · intro d h
    have h₀ : Holds productBox d := grid_at (by push_cast; simpa using h)
    refine ⟨(hB hS hL low h₀ hl' h).positive hb, (hB hS hL high h₀ hl' h).negative hc, ?_⟩
    have h₁ := hold_quad Holds.one Holds.zero h₀ (by rw [abs_of_nonneg h.1]; linarith only [h.2])
    simpa using h₁.lt (frac 52 100) hu
  · intro x hx
    have h₀ : Holds leftBox x := grid_at (by push_cast; constructor <;> linarith only [hx.1,hx.2,hs.2])
    have hx' : x ∈ Icc (0:ℝ) (1/2) := ⟨hx.1,hx.2.trans hs'.2⟩
    refine ⟨(hA hS hL high h₀ hs' hx' hl').lt
      ((four.mul (hQ hS hL high)).add (Holds.two.mul (hH hS hL))) ha, ?_⟩
    simpa using (frac 345 100).lt (hM hS h₀ hs' hx') hm
  · intro x hx
    obtain ⟨t,hx',ho⟩ := select_part _ ht hx
    exact ok_depth hS hL hx' hs' hl' hx ho
  · refine ⟨(hold_radial hS Holds.one.neg).positive hn, ?_⟩
    have h₁ := ((Holds.two.mul hS.exp).div hS).sub
      (four.mul (Holds.one.sub (Holds.two.mul (hS.pow 2))).exp)
    simpa using h₁.lt (frac 504 100) hv

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N13
