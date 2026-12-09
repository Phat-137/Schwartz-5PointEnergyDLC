import FivePointMonotone.Solutions.PhaseDiagram.Domain.Symmetric.Energy

/-!
# Energy and exponent derivative on the segment (s+tδ, tw)

The mean value points for the exponent derivative and for the energy need
not coincide. The interval argument allows any two points of the segment.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N09
open Set
noncomputable section

def Jet.along (J : Jet ℝ) (δ w : ℝ) := J.m*δ + J.w*w
def Jet.quad (J : Jet ℝ) (δ w : ℝ) := J.mm*δ^2 + 2*J.mw*δ*w + J.ww*w^2
def Jet.cross (J : Jet ℝ) (δ w : ℝ) := J.ml*δ + J.wl*w

private lemma segment {s δ w l t : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) :
    Runs (fun x => G (s+x*δ) (x*w) l) t δ w 0 := by
  have hd (a : ℝ) : HasDerivAt (fun x => x*a) a t :=
    ((hasDerivAt_id' t).mul_const a).congr_deriv (one_mul _)
  exact runs_G ((hd δ).const_add s) (hd w) (hasDerivAt_const t l) (mul_nonneg ht hw)

private lemma segment_v {s δ w l t : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) :
    HasDerivAt (fun x => (G (s+x*δ) (x*w) l).v) ((G (s+t*δ) (t*w) l).along δ w) t :=
  (segment (s := s) (δ := δ) (l := l) hw ht).v.congr_deriv
    (by simp [Jet.along])

private lemma segment_along {s δ w l t : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) :
    HasDerivAt (fun x => (G (s+x*δ) (x*w) l).along δ w) ((G (s+t*δ) (t*w) l).quad δ w) t := by
  have h := segment (s := s) (δ := δ) (l := l) hw ht
  exact ((h.m.mul_const δ).add (h.w.mul_const w)).congr_deriv (by unfold Jet.quad; ring)

private lemma segment_l {s δ w l t : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) :
    HasDerivAt (fun x => (G (s+x*δ) (x*w) l).l) ((G (s+t*δ) (t*w) l).cross δ w) t :=
  (segment (s := s) (δ := δ) (l := l) hw ht).l.congr_deriv
    (by simp [Jet.cross])

lemma energy_comparison {s δ w l r : ℝ} (hw : 0 ≤ w)
    (hgt : ∀ t ∈ Ioo (0:ℝ) 1, r < (G (s+t*δ) (t*w) l).quad δ w) :
    (G s 0 l).along δ w + r/2 < (G (s+δ) w l).v - (G s 0 l).v := by
  have h := second_comparison
    (f := fun x => (G (s+x*δ) (x*w) l).v)
    (g := fun x => (G (s+x*δ) (x*w) l).along δ w)
    (fun _ ht => segment_v hw ht.1) (fun _ ht => segment_along hw ht.1) hgt
  simpa only [zero_mul, one_mul, add_zero] using h

private lemma change_on_unit {f g : ℝ → ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t) :
    ∃ t ∈ Ioo (0:ℝ) 1, f 1 - f 0 = g t := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => h x (Ioo_subset_Icc_self hx))
  exact ⟨t,ht,by simpa using he.symm⟩

lemma l_change (s δ w l : ℝ) (hw : 0 ≤ w) :
    ∃ t ∈ Ioo (0:ℝ) 1, (G (s+δ) w l).l - (G s 0 l).l =
      (G (s+t*δ) (t*w) l).cross δ w := by
  simpa only [one_mul, zero_mul, add_zero] using change_on_unit
    (f := fun x => (G (s+x*δ) (x*w) l).l)
    (g := fun x => (G (s+x*δ) (x*w) l).cross δ w)
    (fun _ ht => segment_l hw ht.1)

lemma first_change (s δ w l : ℝ) (hw : 0 ≤ w) :
    ∃ t ∈ Ioo (0:ℝ) 1, (G (s+δ) w l).v - (G s 0 l).v =
      (G (s+t*δ) (t*w) l).along δ w := by
  simpa only [one_mul, zero_mul, add_zero] using change_on_unit
    (f := fun x => (G (s+x*δ) (x*w) l).v)
    (g := fun x => (G (s+x*δ) (x*w) l).along δ w)
    (fun _ ht => segment_v hw ht.1)

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N09
