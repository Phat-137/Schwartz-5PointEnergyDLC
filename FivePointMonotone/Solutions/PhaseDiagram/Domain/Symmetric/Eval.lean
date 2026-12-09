import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.Energy

/-!
# Interval evaluation of the energy jet

The arithmetic propagation rules certify each component separately. They
are applied to the same expression as in the differentiation proof.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N09
open Set Fixed

structure JetHolds (A : Jet Box) (x : Jet ℝ) : Prop where
  v : Holds A.v x.v
  m : Holds A.m x.m
  w : Holds A.w x.w
  l : Holds A.l x.l
  mm : Holds A.mm x.mm
  mw : Holds A.mw x.mw
  ww : Holds A.ww x.ww
  ml : Holds A.ml x.ml
  wl : Holds A.wl x.wl
  ll : Holds A.ll x.ll

namespace JetHolds

variable {a b : Box} {p q : ℝ} {A B : Jet Box} {x y : Jet ℝ}

private lemma const (h : Holds a p) : JetHolds (Jet.const a) (Jet.const p) :=
  ⟨h,Holds.zero,Holds.zero,Holds.zero,Holds.zero,Holds.zero,Holds.zero,
    Holds.zero,Holds.zero,Holds.zero⟩

private lemma fst (h : Holds a p) : JetHolds (Jet.fst a) (Jet.fst p) :=
  ⟨h,Holds.one,Holds.zero,Holds.zero,Holds.zero,Holds.zero,Holds.zero,
    Holds.zero,Holds.zero,Holds.zero⟩

private lemma snd (h : Holds a p) : JetHolds (Jet.snd a) (Jet.snd p) :=
  ⟨h,Holds.zero,Holds.one,Holds.zero,Holds.zero,Holds.zero,Holds.zero,
    Holds.zero,Holds.zero,Holds.zero⟩

private lemma third (h : Holds a p) : JetHolds (Jet.third a) (Jet.third p) :=
  ⟨h,Holds.zero,Holds.zero,Holds.one,Holds.zero,Holds.zero,Holds.zero,
    Holds.zero,Holds.zero,Holds.zero⟩

private lemma plus (hx : JetHolds A x) (hy : JetHolds B y) :
    JetHolds (A.plus B) (x.plus y) :=
  ⟨hx.v.add hy.v, hx.m.add hy.m, hx.w.add hy.w, hx.l.add hy.l, hx.mm.add hy.mm,
    hx.mw.add hy.mw, hx.ww.add hy.ww, hx.ml.add hy.ml, hx.wl.add hy.wl, hx.ll.add hy.ll⟩

private lemma scale (hx : JetHolds A x) (h : Holds a p) :
    JetHolds (Jet.scale a A) (Jet.scale p x) :=
  ⟨h.mul hx.v, h.mul hx.m, h.mul hx.w, h.mul hx.l, h.mul hx.mm, h.mul hx.mw,
    h.mul hx.ww, h.mul hx.ml, h.mul hx.wl, h.mul hx.ll⟩

private lemma times (hx : JetHolds A x) (hy : JetHolds B y) :
    JetHolds (A.times B) (x.times y) :=
  ⟨hx.v.mul hy.v, (hx.m.mul hy.v).add (hx.v.mul hy.m),
    (hx.w.mul hy.v).add (hx.v.mul hy.w), (hx.l.mul hy.v).add (hx.v.mul hy.l),
    (((hx.mm.mul hy.v).add (hx.m.mul hy.m)).add (hx.m.mul hy.m)).add (hx.v.mul hy.mm),
    (((hx.mw.mul hy.v).add (hx.m.mul hy.w)).add (hx.w.mul hy.m)).add (hx.v.mul hy.mw),
    (((hx.ww.mul hy.v).add (hx.w.mul hy.w)).add (hx.w.mul hy.w)).add (hx.v.mul hy.ww),
    (((hx.ml.mul hy.v).add (hx.m.mul hy.l)).add (hx.l.mul hy.m)).add (hx.v.mul hy.ml),
    (((hx.wl.mul hy.v).add (hx.w.mul hy.l)).add (hx.l.mul hy.w)).add (hx.v.mul hy.wl),
    (((hx.ll.mul hy.v).add (hx.l.mul hy.l)).add (hx.l.mul hy.l)).add (hx.v.mul hy.ll)⟩

private lemma unary {f g h : Box → Box} {u v r : ℝ → ℝ} (hx : JetHolds A x)
    (hf : Holds (f A.v) (u x.v)) (hg : Holds (g A.v) (v x.v))
    (hh : Holds (h A.v) (r x.v)) : JetHolds (A.unary f g h) (x.unary u v r) :=
  ⟨hf, hg.mul hx.m, hg.mul hx.w, hg.mul hx.l,
    ((hh.mul hx.m).mul hx.m).add (hg.mul hx.mm),
    ((hh.mul hx.m).mul hx.w).add (hg.mul hx.mw),
    ((hh.mul hx.w).mul hx.w).add (hg.mul hx.ww),
    ((hh.mul hx.m).mul hx.l).add (hg.mul hx.ml),
    ((hh.mul hx.w).mul hx.l).add (hg.mul hx.wl),
    ((hh.mul hx.l).mul hx.l).add (hg.mul hx.ll)⟩

private lemma exp (hx : JetHolds A x) :
    JetHolds (A.unary Box.exp Box.exp Box.exp) (x.unary Real.exp Real.exp Real.exp) :=
  hx.unary hx.v.exp hx.v.exp hx.v.exp

private lemma even (hx : JetHolds A x) (h : x.v ∈ Icc (0:ℝ) 1) :
    JetHolds (A.unary (CBox 0) (CBox 1) (CBox 2)) (x.unary C₀ C₁ C₂) :=
  hx.unary (hold_C₀ hx.v h) (hold_C₁ hx.v h) (hold_C₂ hx.v h)

end JetHolds

def GBox := energyJet Box.exp (CBox 0) (CBox 1) (CBox 2)

lemma hold_G {m w l : ℝ} {a b c : Box} (hm : Holds a m) (hw : Holds b w) (hl : Holds c l)
    (hm' : m ∈ Icc (-(1/5)) (1/5)) (hw' : w ∈ Icc 0 (2/10000)) (hl' : l ∈ Icc (-8) 8) :
    JetHolds (GBox a b c) (G m w l) := by
  have four : Holds 4 4 := by change Holds (Box.lit 4) _; simpa using Holds.num 4
  have sixteen : Holds 16 16 := by change Holds (Box.lit 16) _; simpa using Holds.num 16
  have hl₂ : l*l ≤ 64 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hl'.1) (sub_nonneg.mpr hl'.2)]
  have hm₂ : m*m ≤ 1/25 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hm'.1) (sub_nonneg.mpr hm'.2)]
  have hb : l*l*w ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (mul_self_nonneg _) hw'.1,
      (mul_le_mul hl₂ hw'.2 hw'.1 (by norm_num)).trans (by norm_num)⟩
  have ht : 16*(l*l*w*(m*m)) ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (by norm_num) (mul_nonneg hb.1 (mul_self_nonneg _)),
      (mul_le_mul_of_nonneg_left (mul_le_mul hb.2 hm₂ (mul_self_nonneg _) zero_le_one)
        (by norm_num : (0:ℝ) ≤ 16)).trans (by norm_num)⟩
  have M := JetHolds.fst hm
  have W := JetHolds.snd hw
  have L := JetHolds.third hl
  have M₂ := M.times M
  have B := (L.times L).times W
  have X := (L.times M).scale Holds.one.neg
  have Y := L.times (M₂.plus (W.scale Holds.one.neg))
  have Z := L.times (((M₂.plus W).scale Holds.two).plus (JetHolds.const Holds.one.neg))
  have T := (B.times M₂).scale sixteen
  have P := X.exp.times (B.even hb)
  have R := Z.exp.times (T.even ht)
  exact ((P.scale four).plus (Y.exp.scale four)).plus (R.scale Holds.two)

end FivePointMonotone.Solutions.PhaseDiagram.Domain.N09
