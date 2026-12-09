import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Differentiation along lines and a strict second-order comparison

We keep the same formulas for the real energy and for its interval evaluation.
A jet includes all first and second partials in the coordinates (m,w,l).
Only directional derivatives along a real parameter are needed to certify it.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N09
open Set

structure Jet (α : Type) where
  v : α
  m : α
  w : α
  l : α
  mm : α
  mw : α
  ww : α
  ml : α
  wl : α
  ll : α

namespace Jet

variable {α : Type}

def const [Zero α] (x : α) : Jet α := ⟨x,0,0,0,0,0,0,0,0,0⟩
def fst [Zero α] [One α] (x : α) : Jet α := ⟨x,1,0,0,0,0,0,0,0,0⟩
def snd [Zero α] [One α] (x : α) : Jet α := ⟨x,0,1,0,0,0,0,0,0,0⟩
def third [Zero α] [One α] (x : α) : Jet α := ⟨x,0,0,1,0,0,0,0,0,0⟩

def plus [Add α] (a b : Jet α) : Jet α :=
  ⟨a.v+b.v, a.m+b.m, a.w+b.w, a.l+b.l, a.mm+b.mm, a.mw+b.mw,
    a.ww+b.ww, a.ml+b.ml, a.wl+b.wl, a.ll+b.ll⟩

def scale [Mul α] (c : α) (a : Jet α) : Jet α :=
  ⟨c*a.v, c*a.m, c*a.w, c*a.l, c*a.mm, c*a.mw, c*a.ww, c*a.ml, c*a.wl, c*a.ll⟩

def times [Mul α] [Add α] (a b : Jet α) : Jet α :=
  ⟨a.v*b.v, a.m*b.v+a.v*b.m, a.w*b.v+a.v*b.w, a.l*b.v+a.v*b.l,
    a.mm*b.v+a.m*b.m+a.m*b.m+a.v*b.mm, a.mw*b.v+a.m*b.w+a.w*b.m+a.v*b.mw,
    a.ww*b.v+a.w*b.w+a.w*b.w+a.v*b.ww, a.ml*b.v+a.m*b.l+a.l*b.m+a.v*b.ml,
    a.wl*b.v+a.w*b.l+a.l*b.w+a.v*b.wl, a.ll*b.v+a.l*b.l+a.l*b.l+a.v*b.ll⟩

def unary [Mul α] [Add α] (a : Jet α) (f g h : α → α) : Jet α :=
  let d := g a.v
  let e := h a.v
  ⟨f a.v, d*a.m, d*a.w, d*a.l, e*a.m*a.m+d*a.mm, e*a.m*a.w+d*a.mw,
    e*a.w*a.w+d*a.ww, e*a.m*a.l+d*a.ml, e*a.w*a.l+d*a.wl, e*a.l*a.l+d*a.ll⟩

end Jet

noncomputable section

/-- The derivatives of a jet along a curve with velocity (a,b,c) at t. -/
structure Runs (f : ℝ → Jet ℝ) (t a b c : ℝ) : Prop where
  v : HasDerivAt (fun x => (f x).v) ((f t).m*a+(f t).w*b+(f t).l*c) t
  m : HasDerivAt (fun x => (f x).m) ((f t).mm*a+(f t).mw*b+(f t).ml*c) t
  w : HasDerivAt (fun x => (f x).w) ((f t).mw*a+(f t).ww*b+(f t).wl*c) t
  l : HasDerivAt (fun x => (f x).l) ((f t).ml*a+(f t).wl*b+(f t).ll*c) t

namespace Runs

variable {t a b c : ℝ} {f g : ℝ → Jet ℝ} {p : ℝ → ℝ}

lemma const (k : ℝ) : Runs (fun _ => Jet.const k) t a b c := by
  constructor <;> simp [Jet.const, hasDerivAt_const]

lemma fst (hp : HasDerivAt p a t) : Runs (fun x => Jet.fst (p x)) t a b c := by
  constructor <;> simp [Jet.fst, hasDerivAt_const, hp]

lemma snd (hp : HasDerivAt p b t) : Runs (fun x => Jet.snd (p x)) t a b c := by
  constructor <;> simp [Jet.snd, hasDerivAt_const, hp]

lemma third (hp : HasDerivAt p c t) : Runs (fun x => Jet.third (p x)) t a b c := by
  constructor <;> simp [Jet.third, hasDerivAt_const, hp]

lemma plus (hf : Runs f t a b c) (hg : Runs g t a b c) :
    Runs (fun x => (f x).plus (g x)) t a b c := by
  constructor
  · exact (hf.v.add hg.v).congr_deriv (by simp only [Jet.plus]; ring)
  · exact (hf.m.add hg.m).congr_deriv (by simp only [Jet.plus]; ring)
  · exact (hf.w.add hg.w).congr_deriv (by simp only [Jet.plus]; ring)
  · exact (hf.l.add hg.l).congr_deriv (by simp only [Jet.plus]; ring)

lemma scale (hf : Runs f t a b c) (k : ℝ) :
    Runs (fun x => Jet.scale k (f x)) t a b c := by
  constructor
  · exact (hf.v.const_mul k).congr_deriv (by simp only [Jet.scale]; ring)
  · exact (hf.m.const_mul k).congr_deriv (by simp only [Jet.scale]; ring)
  · exact (hf.w.const_mul k).congr_deriv (by simp only [Jet.scale]; ring)
  · exact (hf.l.const_mul k).congr_deriv (by simp only [Jet.scale]; ring)

lemma times (hf : Runs f t a b c) (hg : Runs g t a b c) :
    Runs (fun x => (f x).times (g x)) t a b c := by
  constructor
  · exact (hf.v.mul hg.v).congr_deriv (by simp only [Jet.times]; ring)
  · exact ((hf.m.mul hg.v).add (hf.v.mul hg.m)).congr_deriv (by simp only [Jet.times]; ring)
  · exact ((hf.w.mul hg.v).add (hf.v.mul hg.w)).congr_deriv (by simp only [Jet.times]; ring)
  · exact ((hf.l.mul hg.v).add (hf.v.mul hg.l)).congr_deriv (by simp only [Jet.times]; ring)

lemma unary (hf : Runs f t a b c) {u v : ℝ → ℝ} (r : ℝ → ℝ)
    (hu : HasDerivAt u (v (f t).v) (f t).v) (hv : HasDerivAt v (r (f t).v) (f t).v) :
    Runs (fun x => (f x).unary u v r) t a b c := by
  have hd := hv.comp t hf.v
  constructor
  · exact (hu.comp t hf.v).congr_deriv (by simp only [Jet.unary]; ring)
  · exact (hd.mul hf.m).congr_deriv (by simp only [Jet.unary, Function.comp_apply]; ring)
  · exact (hd.mul hf.w).congr_deriv (by simp only [Jet.unary, Function.comp_apply]; ring)
  · exact (hd.mul hf.l).congr_deriv (by simp only [Jet.unary, Function.comp_apply]; ring)

lemma exp (hf : Runs f t a b c) :
    Runs (fun x => (f x).unary Real.exp Real.exp Real.exp) t a b c :=
  hf.unary _ (Real.hasDerivAt_exp _) (Real.hasDerivAt_exp _)

end Runs

/-- Strict second-order comparison on the unit segment, obtained by
applying the ordinary mean value theorem to the remainder and its derivative. -/
lemma second_comparison {f g h : ℝ → ℝ} {r : ℝ}
    (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt g (h x) x)
    (hgt : ∀ x ∈ Ioo (0:ℝ) 1, r < h x) :
    g 0 + r/2 < f 1 - f 0 := by
  let F := fun x => f x - r/2*x^2
  let G := fun x => g x - r*x
  have dF (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt F (G x) x :=
    ((hf x hx).sub ((hasDerivAt_pow 2 x).const_mul (r/2))).congr_deriv
      (by dsimp [G]; norm_num; ring)
  have dG (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt G (h x-r) x :=
    ((hg x hx).sub ((hasDerivAt_id' x).const_mul r)).congr_deriv (by ring)
  obtain ⟨x,hx,ex⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (fun t ht => (dF t ht).continuousAt.continuousWithinAt)
    (fun t ht => dF t (Ioo_subset_Icc_self ht))
  have sub : Icc (0:ℝ) x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2.le
  obtain ⟨y,hy,ey⟩ := exists_hasDerivAt_eq_slope G (fun t => h t-r) hx.1
    (fun t ht => (dG t (sub ht)).continuousAt.continuousWithinAt)
    (fun t ht => dG t (sub (Ioo_subset_Icc_self ht)))
  have he := (eq_div_iff (sub_pos.mpr hx.1).ne').mp ey
  have hpos := mul_pos (sub_pos.mpr (hgt y ⟨hy.1, hy.2.trans hx.2⟩)) (sub_pos.mpr hx.1)
  rw [he] at hpos
  simp [F,G] at ex hpos
  linarith

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N09
