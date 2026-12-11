import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.ExteriorPolys

/-!
# Exterior derivative signs on the endpoint charts

Each chart checks eight polynomial differences on the entire interval
where the continued multiplier is nonnegative. The accepted recurrence
then propagates strict positivity to every coefficient order.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
open FivePointMonotone.PhaseDiagram.Domain Arc Fixed

def signedPoint (n : ℤ) : Box := ⟨n*S,n*S,true⟩

def boxHorner {α : Type} (f : α → Box) (X : Box) : List α → Box
  | [] => 0
  | a :: rest => f a + X * boxHorner f X rest

def polyBox (p : Table) (R D C : Box) : Box :=
  boxHorner (boxHorner (boxHorner signedPoint C) D) R p

def continuationBox (R Q : Box) : Box :=
  ⟨R.lo,(R+Q/2).hi,R.ok && (R+Q/2).ok⟩

def exteriorCheck (R D Q : Box) : Bool :=
  let X := continuationBox R Q
  let C := 2*R+Q
  R.pos && Q.pos && (1/2-D-X*D).pos &&
    [exteriorPoly0,exteriorPoly1,exteriorPoly2,exteriorPoly3,
      exteriorPoly4,exteriorPoly5,exteriorPoly6,exteriorPoly7].all
      (fun p => (polyBox p X D C).pos)

private theorem hold_signedPoint (n : ℤ) : Holds (signedPoint n) (n:ℝ) := by
  intro _
  simp only [signedPoint, Int.cast_mul, le_refl, and_self]

private theorem hold_boxHorner {α : Type} {f : α → Box} {g : α → ℝ}
    {X : Box} {x : ℝ} (hx : Holds X x) (hf : ∀ a, Holds (f a) (g a))
    (as : List α) : Holds (boxHorner f X as) (horner g x as) := by
  induction as with
  | nil => exact Holds.zero
  | cons a as ih => exact (hf a).add (hx.mul ih)

theorem hold_polyBox {R D C : Box} {r d c : ℝ} (hr : Holds R r)
    (hd : Holds D d) (hc : Holds C c) (p : Table) :
    Holds (polyBox p R D C) (poly p r d c) :=
  hold_boxHorner hr (hold_boxHorner hd (hold_boxHorner hc hold_signedPoint)) p

theorem hold_continuationBox {R Q : Box} {r q x : ℝ}
    (hr : Holds R r) (hq : Holds Q q) (hlo : r ≤ x) (hhi : x ≤ r+q/2) :
    Holds (continuationBox R Q) x := by
  intro h
  obtain ⟨hR,hX⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨(hr hR).1.trans (mul_le_mul_of_nonneg_right hlo Holds.spos.le),
    (mul_le_mul_of_nonneg_right hhi Holds.spos.le).trans
      ((hr.add (hq.div Holds.two)) hX).2⟩

private theorem scaled_positive {factor value d p : ℝ}
    (h : factor*value = d*p) (hf : 0 ≤ factor) (hd : 0 < d) (hp : 0 < p) :
    0 < value :=
  pos_of_mul_pos_right (h.symm ▸ mul_pos hd hp) hf

theorem exteriorCheck_sound {R D Q : Box} {r d q a : ℝ}
    (hr : Holds R r) (hd : Holds D d) (hq : Holds Q q) (hdpos : 0 < d)
    (hc : exteriorCheck R D Q = true)
    (haa : r*d ≤ a) (hB : 0 ≤ q*d-2*(a-r*d))
    (n : ℕ) (hn : 2 ≤ n) :
    0 < deriv (fun x => coeff n (x,1/2-d) (q*d-2*(x-r*d))) a := by
  simp only [exteriorCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hR,hQ⟩,hgap⟩,hpolys⟩ := hc
  let x := a/d
  let c := 2*r+q
  have hxd : x*d = a := div_mul_cancel₀ a hdpos.ne'
  have hlo : r ≤ x := (le_div_iff₀ hdpos).mpr haa
  have hhi : x ≤ r+q/2 := by
    apply (div_le_iff₀ hdpos).mpr
    nlinarith only [hB]
  have hx := hold_continuationBox hr hq hlo hhi
  have hC : Holds (2*R+Q) c := (Holds.two.mul hr).add hq
  have hab : x*d < 1/2-d := by
    have h := (((Holds.one.div Holds.two).sub hd).sub (hx.mul hd)).positive hgap
    linarith only [h]
  have hxpos : 0 < x*d := mul_pos ((hr.positive hR).trans_le hlo) hdpos
  have hb : 1/2-d < (1:ℝ)/2 := by linarith only [hdpos]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hpolys
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := hpolys
  have hp (p : Table) (h : (polyBox p (continuationBox R Q) D (2*R+Q)).pos = true) :
      0 < poly p x d c := (hold_polyBox hx hd hC p).positive h
  have hi : Initial (x*d) (1/2-d) (c*d) :=
    ⟨scaled_positive (exterior_eq0 x d c hab) (by positivity) hdpos (hp _ h0),
     scaled_positive (exterior_eq1 x d c hab) (by positivity) hdpos (hp _ h1),
     scaled_positive (exterior_eq2 x d c hab) (by positivity) hdpos (hp _ h2),
     scaled_positive (exterior_eq3 x d c hab) (by positivity) hdpos (hp _ h3),
     scaled_positive (exterior_eq4 x d c hab) (by positivity) hdpos (hp _ h4),
     scaled_positive (exterior_eq5 x d c hab) (by positivity) hdpos (hp _ h5),
     scaled_positive (exterior_eq6 x d c hab) (by positivity) hdpos (hp _ h6),
     scaled_positive (exterior_eq7 x d c hab) (by positivity) hdpos (hp _ h7)⟩
  have hrate := rates_positive hxpos hab hb hi n hn
  rw [hxd] at hrate hab
  rw [coeff_deriv hab (r*d) (q*d) n hn]
  have hcweight : q*d-2*(a-r*d) = c*d-2*a := by dsimp [c]; ring
  rw [hcweight]
  exact mul_pos (by exact_mod_cast (show 0 < n by omega)) hrate

end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
