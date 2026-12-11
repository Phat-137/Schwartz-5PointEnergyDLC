import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.RootCurve

/-!
# A continuous decreasing family of common zeros

The two equations and their coordinate derivatives are supplied explicitly.
Two scalar intermediate value arguments give each zero. Secant bounds
prove uniqueness, order, and agreement at shared chart endpoints.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Root
open Set
open Arc (Inside Sample in_window)
noncomputable section

structure System where
  H : ℝ → ℝ → ℝ → ℝ
  G : ℝ → ℝ → ℝ → ℝ
  Ha : ℝ → ℝ → ℝ → ℝ
  Hb : ℝ → ℝ → ℝ → ℝ
  Hl : ℝ → ℝ → ℝ → ℝ
  Ga : ℝ → ℝ → ℝ → ℝ
  Gb : ℝ → ℝ → ℝ → ℝ
  Gl : ℝ → ℝ → ℝ → ℝ
  hc : Continuous (fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2)
  gc : Continuous (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)
  der_Ha : ∀ x y z, HasDerivAt (fun t => H t y z) (Ha x y z) x
  der_Hb : ∀ x y z, HasDerivAt (fun t => H x t z) (Hb x y z) y
  der_Hl : ∀ x y z, HasDerivAt (H x y) (Hl x y z) z
  der_Ga : ∀ x y z, HasDerivAt (fun t => G t y z) (Ga x y z) x
  der_Gb : ∀ x y z, HasDerivAt (fun t => G x t z) (Gb x y z) y
  der_Gl : ∀ x y z, HasDerivAt (G x y) (Gl x y z) z

variable (sys : System)

structure Slopes (a b l u d v ha hb hl ga gb gl : ℝ) : Prop where
  ha' : Sample a b l u d v sys.Ha ha
  hb' : Sample a b l u d v sys.Hb hb
  hl' : Sample a b l u d v sys.Hl hl
  ga' : Sample a b l u d v sys.Ga ga
  gb' : Sample a b l u d v sys.Gb gb
  gl' : Sample a b l u d v sys.Gl gl

def stepA (a b l p q ha hb hl ga gb gl dx dy dz : ℝ) :=
  -(p*sys.H a b l + q*sys.G a b l) + (1-(p*ha+q*ga))*dx -
    (p*hb+q*gb)*dy - (p*hl+q*gl)*dz

def stepL (a b l r t ha hb hl ga gb gl dx dy dz : ℝ) :=
  -(r*sys.H a b l + t*sys.G a b l) - (r*ha+t*ga)*dx -
    (r*hb+t*gb)*dy + (1-(r*hl+t*gl))*dz

structure Valid (a b l u d v p q r t : ℝ) : Prop where
  up : 0 < u
  dp : 0 < d
  vp : 0 < v
  inv : p*t-q*r ≠ 0
  signs : ∀ ha hb hl ga gb gl, Slopes sys a b l u d v ha hb hl ga gb gl →
    0 < p*ha+q*ga ∧ ha*gl-hl*ga < 0 ∧ 0 < hb*ga-ha*gb
  maps : ∀ ha hb hl ga gb gl, Slopes sys a b l u d v ha hb hl ga gb gl →
    ∀ dx dy dz : ℝ, |dx| ≤ u → |dy| ≤ d → |dz| ≤ v →
      |stepA sys a b l p q ha hb hl ga gb gl dx dy dz| ≤ u ∧
      |stepL sys a b l r t ha hb hl ga gb gl dx dy dz| ≤ v

def Transfer (a b l u d v p q r t a' l' u' v' : ℝ) : Prop :=
  ∀ ha hb hl ga gb gl, Slopes sys a b l u d v ha hb hl ga gb gl →
  ∀ dx dz : ℝ, |dx| ≤ u → |dz| ≤ v →
    |a+stepA sys a b l p q ha hb hl ga gb gl dx d dz-a'| ≤ u' ∧
    |l+stepL sys a b l r t ha hb hl ga gb gl dx d dz-l'| ≤ v'

private lemma mean_inc {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    {x y a u : ℝ} (hx : |x-a| ≤ u) (hy : |y-a| ≤ u) (h : x < y) :
    ∃ t, |t-a| ≤ u ∧ f y - f x = g t * (y-x) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  have h₁ := in_window.mp hx
  have h₂ := in_window.mp hy
  exact ⟨t,in_window.mpr ⟨h₁.1.trans ht.1.le,ht.2.le.trans h₂.2⟩,
    ((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩

private lemma mean {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    {x y a u : ℝ} (hx : |x-a| ≤ u) (hy : |y-a| ≤ u) :
    ∃ t, |t-a| ≤ u ∧ f y - f x = g t * (y-x) := by
  rcases lt_trichotomy x y with h | rfl | h
  · exact mean_inc hf hx hy h
  · exact ⟨x,hx,by ring⟩
  · obtain ⟨t,ht,he⟩ := mean_inc hf hy hx h
    exact ⟨t,ht,by linarith only [he]⟩

variable {a b l u d v x y z X Y Z : ℝ}


private lemma increments {f fa fb fl : ℝ → ℝ → ℝ → ℝ}
    (ha : ∀ x y z, HasDerivAt (fun t => f t y z) (fa x y z) x)
    (hb : ∀ x y z, HasDerivAt (fun t => f x t z) (fb x y z) y)
    (hl : ∀ x y z, HasDerivAt (f x y) (fl x y z) z)
    (h : Inside a b l u d v x y z) (h' : Inside a b l u d v X Y Z) :
    ∃ i j k, Sample a b l u d v fa i ∧ Sample a b l u d v fb j ∧ Sample a b l u d v fl k ∧
      f X Y Z - f x y z = i*(X-x) + j*(Y-y) + k*(Z-z) := by
  obtain ⟨i,hi,ei⟩ := mean (g := fun t => fa t y z) (fun t => ha t y z) h.fst h'.fst
  obtain ⟨j,hj,ej⟩ := mean (g := fun t => fb X t z) (fun t => hb X t z) h.snd h'.snd
  obtain ⟨k,hk,ek⟩ := mean (hl X Y) h.last h'.last
  exact ⟨_,_,_, ⟨i,y,z,hi,h.snd,h.last,rfl⟩, ⟨X,j,z,h'.fst,hj,h.last,rfl⟩,
    ⟨X,Y,k,h'.fst,h'.snd,hk,rfl⟩,by linarith only [ei,ej,ek]⟩

lemma secants (h : Inside a b l u d v x y z) (h' : Inside a b l u d v X Y Z) :
    ∃ ha hb hl ga gb gl, Slopes sys a b l u d v ha hb hl ga gb gl ∧
      sys.H X Y Z - sys.H x y z = ha*(X-x) + hb*(Y-y) + hl*(Z-z) ∧
      sys.G X Y Z - sys.G x y z = ga*(X-x) + gb*(Y-y) + gl*(Z-z) := by
  obtain ⟨ha,hb,hl,i,j,k,he⟩ := increments sys.der_Ha sys.der_Hb sys.der_Hl h h'
  obtain ⟨ga,gb,gl,m,n,o,ge⟩ := increments sys.der_Ga sys.der_Gb sys.der_Gl h h'
  exact ⟨ha,hb,hl,ga,gb,gl,⟨i,j,k,m,n,o⟩,he,ge⟩

def row (p q x y z : ℝ) := p*sys.H x y z + q*sys.G x y z

def ZeroAt (x y z : ℝ) : Prop := sys.H x y z = 0 ∧ sys.G x y z = 0

variable {sys : System}

variable {a b l u d v p q r t x y z X Y Z : ℝ}

namespace Valid
variable (h : Valid sys a b l u d v p q r t)
include h

lemma center : Inside a b l u d v a b l :=
  ⟨by simpa using h.up.le, by simpa using h.dp.le, by simpa using h.vp.le⟩

private lemma update (hi : Inside a b l u d v x y z) :
    ∃ ha hb hl ga gb gl, Slopes sys a b l u d v ha hb hl ga gb gl ∧
      x-row sys p q x y z-a = stepA sys a b l p q ha hb hl ga gb gl (x-a) (y-b) (z-l) ∧
      z-row sys r t x y z-l = stepL sys a b l r t ha hb hl ga gb gl (x-a) (y-b) (z-l) := by
  obtain ⟨ha,hb,hl,ga,gb,gl,hj,h₁,h₂⟩ := secants sys h.center hi
  refine ⟨ha,hb,hl,ga,gb,gl,hj,?_,?_⟩
  · unfold row stepA
    linear_combination -p*h₁ - q*h₂
  · unfold row stepL
    linear_combination -r*h₁ - t*h₂

lemma invariant (hi : Inside a b l u d v x y z) :
    |x-row sys p q x y z-a| ≤ u ∧ |z-row sys r t x y z-l| ≤ v := by
  obtain ⟨ha,hb,hl,ga,gb,gl,hj,e₁,e₂⟩ := h.update hi
  rw [e₁,e₂]
  exact h.maps _ _ _ _ _ _ hj _ _ _ hi.fst hi.snd hi.last

lemma transfer {a' l' u' v' : ℝ} (ht : Transfer sys a b l u d v p q r t a' l' u' v')
    (hi : Inside a b l u d v x (b+d) z) (hz : ZeroAt sys x (b+d) z) :
    |x-a'| ≤ u' ∧ |z-l'| ≤ v' := by
  obtain ⟨ha,hb,hl,ga,gb,gl,hj,e₁,e₂⟩ := h.update hi
  have he := ht _ _ _ _ _ _ hj _ _ hi.fst hi.last
  rw [show b+d-b = d by ring] at e₁ e₂
  rw [← e₁,← e₂] at he
  simpa only [row,hz.1,hz.2,mul_zero,zero_add,sub_zero,add_sub_cancel] using he

lemma row_mono (hy : |y-b| ≤ d) (hz : |z-l| ≤ v) :
    StrictMonoOn (fun x => row sys p q x y z) (Icc (a-u) (a+u)) := by
  intro x hx X hX hlt
  obtain ⟨ha,hb,hl,ga,gb,gl,hj,e₁,e₂⟩ := secants sys
    (show Inside a b l u d v x y z from ⟨in_window.mpr hx,hy,hz⟩)
    (show Inside a b l u d v X y z from ⟨in_window.mpr hX,hy,hz⟩)
  have hs := (h.signs _ _ _ _ _ _ hj).1
  change row sys p q x y z < row sys p q X y z
  unfold row
  have he : p*sys.H X y z + q*sys.G X y z - (p*sys.H x y z + q*sys.G x y z) = (p*ha+q*ga)*(X-x) := by
    linear_combination p*e₁ + q*e₂
  exact sub_pos.mp (he.symm ▸ mul_pos hs (sub_pos.mpr hlt))

private lemma compare (h₁ : Inside a b l u d v x y z) (h₂ : Inside a b l u d v X Y Z)
    (e₁ : ZeroAt sys x y z) (e₂ : ZeroAt sys X Y Z) :
    (y = Y → x = X ∧ z = Z) ∧ (y < Y → Z < z) := by
  obtain ⟨ha,hb,hl,ga,gb,gl,hj,E,F⟩ := secants sys h₁ h₂
  obtain ⟨_,hdet,hs⟩ := h.signs _ _ _ _ _ _ hj
  rw [e₂.1,e₁.1,sub_zero] at E
  rw [e₂.2,e₁.2,sub_zero] at F
  have eq : (ha*gl-hl*ga)*(Z-z) = (hb*ga-ha*gb)*(Y-y) := by
    linear_combination ga*E - ha*F
  constructor
  · intro hxy
    have hz : Z-z = 0 := (mul_eq_zero.mp (eq.trans (by rw [hxy,sub_self,mul_zero]))).resolve_left
      hdet.ne
    have hx : (ha*gl-hl*ga)*(X-x) = 0 := by
      rw [hxy] at E F
      linear_combination hl*F - gl*E
    exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdet.ne)).symm,
      (sub_eq_zero.mp hz).symm⟩
  · intro hxy
    have hpos := mul_pos hs (sub_pos.mpr hxy)
    exact sub_neg.mp (neg_of_mul_pos_right (eq ▸ hpos) hdet.le)

lemma unique (h₁ : Inside a b l u d v x y z) (h₂ : Inside a b l u d v X y Z)
    (e₁ : ZeroAt sys x y z) (e₂ : ZeroAt sys X y Z) : x = X ∧ z = Z :=
  (h.compare h₁ h₂ e₁ e₂).1 rfl

lemma decreasing (h₁ : Inside a b l u d v x y z) (h₂ : Inside a b l u d v X Y Z)
    (e₁ : ZeroAt sys x y z) (e₂ : ZeroAt sys X Y Z) (hy : y < Y) : Z < z :=
  (h.compare h₁ h₂ e₁ e₂).2 hy

end Valid
private lemma row_cont {X : Type} [TopologicalSpace X] {x y z : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) (p q : ℝ) :
    Continuous fun w => row sys p q (x w) (y w) (z w) := by
  exact ((sys.hc.comp (hx.prodMk (hy.prodMk hz))).const_mul p).add
    ((sys.gc.comp (hx.prodMk (hy.prodMk hz))).const_mul q)

namespace Valid
variable (h : Valid sys a b l u d v p q r t)
include h

private lemma solve_first (hy : |y-b| ≤ d) (z : Icc (l-v) (l+v)) :
    ∃ x : Icc (a-u) (a+u), row sys p q x y z = 0 := by
  have hu : a-u ≤ a+u := by linarith only [h.up]
  have hz := in_window.mpr z.property
  have h₁ := (in_window.mp (h.invariant
    ⟨in_window.mpr (left_mem_Icc.mpr hu),hy,hz⟩).1).1
  have h₂ := (in_window.mp (h.invariant
    ⟨in_window.mpr (right_mem_Icc.mpr hu),hy,hz⟩).1).2
  have hc : Continuous (fun x => row sys p q x y z) :=
    row_cont continuous_id continuous_const continuous_const p q
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hu hc.continuousOn
    (show 0 ∈ Icc _ _ from ⟨by linarith only [h₁],by linarith only [h₂]⟩)
  exact ⟨⟨x,hx⟩,he⟩

private lemma first_curve (hy : |y-b| ≤ d) :
    ∃ A : Icc (l-v) (l+v) → Icc (a-u) (a+u), Continuous A ∧
      ∀ z : Icc (l-v) (l+v), row sys p q (A z) y z = 0 := by
  choose A hA using h.solve_first hy
  refine ⟨A,continuous_of_isClosed_graph ?_,hA⟩
  have he : Function.graph A =
      {w : Icc (l-v) (l+v) × Icc (a-u) (a+u) | row sys p q w.2 y w.1 = 0} := by
    ext ⟨z,x⟩
    rw [Function.mem_graph]
    change A z = x ↔ row sys p q x y z = 0
    refine ⟨fun e => e ▸ hA z, fun e => Subtype.ext ?_⟩
    exact (h.row_mono hy (in_window.mpr z.property)).injOn (A z).property x.property
      ((hA z).trans e.symm)
  rw [he]
  exact isClosed_eq (row_cont (continuous_subtype_val.comp continuous_snd) continuous_const
    (continuous_subtype_val.comp continuous_fst) p q) continuous_const

lemma exists_zero (hy : |y-b| ≤ d) :
    ∃ x z, Inside a b l u d v x y z ∧ ZeroAt sys x y z := by
  obtain ⟨A,hA,h₁⟩ := h.first_curve hy
  have hz : l-v ≤ l+v := by linarith only [h.vp]
  let z₀ : Icc (l-v) (l+v) := ⟨l-v,left_mem_Icc.mpr hz⟩
  let z₁ : Icc (l-v) (l+v) := ⟨l+v,right_mem_Icc.mpr hz⟩
  have he (z : Icc (l-v) (l+v)) : Inside a b l u d v (A z) y z :=
    ⟨in_window.mpr (A z).property,hy,in_window.mpr z.property⟩
  have hlo : row sys r t (A z₀) y z₀ ≤ 0 := by
    have h₂ := (in_window.mp (h.invariant (he z₀)).2).1
    change l-v ≤ l-v-row sys r t (A z₀) y z₀ at h₂
    linarith only [h₂]
  have hhi : 0 ≤ row sys r t (A z₁) y z₁ := by
    have h₂ := (in_window.mp (h.invariant (he z₁)).2).2
    change l+v-row sys r t (A z₁) y z₁ ≤ l+v at h₂
    linarith only [h₂]
  have hc : Continuous (fun z : Icc (l-v) (l+v) => row sys r t (A z) y z) :=
    row_cont (continuous_subtype_val.comp hA) continuous_const continuous_subtype_val r t
  let _ : PreconnectedSpace (Icc (l-v) (l+v)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨z,h₂⟩ := intermediate_value_univ z₀ z₁ hc ⟨hlo,hhi⟩
  have h₃ := h₁ z
  change row sys r t (A z) y z = 0 at h₂
  unfold row at h₂ h₃
  refine ⟨_,_,he z,?_,?_⟩
  · have hh : (p*t-q*r)*sys.H (A z) y z = 0 := by linear_combination t*h₃ - q*h₂
    exact (mul_eq_zero.mp hh).resolve_left h.inv
  · have hg : (p*t-q*r)*sys.G (A z) y z = 0 := by linear_combination p*h₂ - r*h₃
    exact (mul_eq_zero.mp hg).resolve_left h.inv

end Valid
namespace Valid
variable {a b l u d v p q r t : ℝ} (h : Valid sys a b l u d v p q r t)
include h

private lemma continuous_pair :
    ∃ f : Icc (b-d) (b+d) → Icc (a-u) (a+u) × Icc (l-v) (l+v),
      Continuous f ∧ ∀ y, ZeroAt sys (f y).1 y (f y).2 := by
  have hex (y : Icc (b-d) (b+d)) :
      ∃ w : Icc (a-u) (a+u) × Icc (l-v) (l+v), ZeroAt sys w.1 y w.2 := by
    obtain ⟨x,z,hi,hz⟩ := h.exists_zero (in_window.mpr y.property)
    exact ⟨(⟨x,in_window.mp hi.fst⟩,⟨z,in_window.mp hi.last⟩),hz⟩
  choose f hf using hex
  refine ⟨f,continuous_of_isClosed_graph ?_,hf⟩
  have he : Function.graph f =
      {w : Icc (b-d) (b+d) × Icc (a-u) (a+u) × Icc (l-v) (l+v) |
        ZeroAt sys w.2.1 w.1 w.2.2} := by
    ext ⟨y,x,z⟩
    rw [Function.mem_graph]
    change f y = (x,z) ↔ ZeroAt sys x y z
    refine ⟨fun e => by simpa only [e] using hf y,fun e => ?_⟩
    obtain ⟨h₁,h₂⟩ := h.unique
      ⟨in_window.mpr (f y).1.property,in_window.mpr y.property,in_window.mpr (f y).2.property⟩
      ⟨in_window.mpr x.property,in_window.mpr y.property,in_window.mpr z.property⟩ (hf y) e
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  rw [he]
  simp only [ZeroAt,Set.ofPred_and]
  apply IsClosed.inter
  · refine isClosed_eq ?_ continuous_const
    exact sys.hc.comp ((continuous_subtype_val.comp continuous_snd.fst).prodMk
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd.snd)))
  · refine isClosed_eq ?_ continuous_const
    exact sys.gc.comp ((continuous_subtype_val.comp continuous_snd.fst).prodMk
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd.snd)))

lemma curve :
    ∃ A L : ℝ → ℝ, ContinuousOn A (Icc (b-d) (b+d)) ∧
      ContinuousOn L (Icc (b-d) (b+d)) ∧ StrictAntiOn L (Icc (b-d) (b+d)) ∧
      ∀ y ∈ Icc (b-d) (b+d), Inside a b l u d v (A y) y (L y) ∧ ZeroAt sys (A y) y (L y) := by
  classical
  obtain ⟨f,hf,hz⟩ := h.continuous_pair
  let A (y : ℝ) : ℝ := if hy : y ∈ Icc (b-d) (b+d) then (f ⟨y,hy⟩).1 else 0
  let L (y : ℝ) : ℝ := if hy : y ∈ Icc (b-d) (b+d) then (f ⟨y,hy⟩).2 else 0
  have hA (y : Icc (b-d) (b+d)) : A y = (f y).1 := dite_eq_left y.property
  have hL (y : Icc (b-d) (b+d)) : L y = (f y).2 := dite_eq_left y.property
  have hr (y : ℝ) (hy : y ∈ Icc (b-d) (b+d)) :
      Inside a b l u d v (A y) y (L y) ∧ ZeroAt sys (A y) y (L y) := by
    rw [show A y = (f ⟨y,hy⟩).1 from hA ⟨y,hy⟩,show L y = (f ⟨y,hy⟩).2 from hL ⟨y,hy⟩]
    exact ⟨⟨in_window.mpr (f ⟨y,hy⟩).1.property,in_window.mpr hy,
      in_window.mpr (f ⟨y,hy⟩).2.property⟩,hz ⟨y,hy⟩⟩
  refine ⟨A,L,continuousOn_iff_continuous_domRestrict.mpr ?_,
    continuousOn_iff_continuous_domRestrict.mpr ?_,?_,hr⟩
  · exact (continuous_subtype_val.comp hf.fst).congr (fun y => (hA y).symm)
  · exact (continuous_subtype_val.comp hf.snd).congr (fun y => (hL y).symm)
  · intro y hy Y hY hlt
    exact h.decreasing (hr y hy).1 (hr Y hY).1 (hr y hy).2 (hr Y hY).2 hlt

end Valid
end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Root
