import FivePointMonotone.Solutions.PhaseDiagram.Domain.N13.ConeDefs

/-!
# Uniform bounds for the polynomial comparison

We check just fourteen radial strips. Within a strip the product variable
v spans the whole interval [0, 37/1000]. The last two signs control the
slope and value of a quadratic minorant at u = 2v.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N13
open FivePointMonotone.PhaseDiagram.Domain Fixed N12 Set

private def test (t : Tile) : Bool :=
  let s := t.SB
  let l := t.LB
  let x := (l * -s).exp
  let z := (l*(2*s.pow 2-1)).exp
  let a := l.pow 2*x + z*(2*l+8*l.pow 2*s.pow 2)
  let b := x*l.pow 3/3 - z*(8*l.pow 2*s+32*l.pow 3*s.pow 3/3)
  let c := x*l.pow 4/12
  let e := x*l.pow 5/60
  let d := 2*l.pow 2*(l*s.pow 2).exp*(1-l*s.pow 2/3)
  let r := 4*c-2*b-37/100*e
  let v : Box := ⟨0,37*10^23,true⟩
  a.pos && b.pos && d.pos && e.pos && r.pos && (c-74/1000*e).pos &&
    (3*b-4*(a+r*v)).pos &&
    (4*a-6*b+2*c+d*(1-2*s).pow 2+v*(4*r-10*e)).pos

set_option maxHeartbeats 2000000 in
private theorem checked : tiles.all test = true := by decide +kernel

noncomputable section

def coeff (b c e : ℝ) := 4*c-2*b-37/100*e

structure ConeBounds (s v a b c e d : ℝ) : Prop where
  apos : 0 < a
  bpos : 0 < b
  dpos : 0 < d
  epos : 0 < e
  rpos : 0 < coeff b c e
  fourth : 0 < c-74/1000*e
  slope : 0 < 3*b-4*(a+coeff b c e*v)
  value : 0 < 4*a-6*b+2*c+d*(1-2*s)^2+v*(4*coeff b c e-10*e)

private lemma h3 : Holds 3 3 := by
  change Holds (Box.lit 3) _
  simpa using Holds.num 3

private lemma h4 : Holds 4 4 := by
  change Holds (Box.lit 4) _
  simpa using Holds.num 4

private lemma h6 : Holds 6 6 := by
  change Holds (Box.lit 6) _
  simpa using Holds.num 6

private lemma h8 : Holds 8 8 := by
  change Holds (Box.lit 8) _
  simpa using Holds.num 8

private lemma h10 : Holds 10 10 := by
  change Holds (Box.lit 10) _
  simpa using Holds.num 10

private lemma h12 : Holds 12 12 := by
  change Holds (Box.lit 12) _
  simpa using Holds.num 12

private lemma h32 : Holds 32 32 := by
  change Holds (Box.lit 32) _
  simpa using Holds.num 32

private lemma h37 : Holds 37 37 := by
  change Holds (Box.lit 37) _
  simpa using Holds.num 37

private lemma h60 : Holds 60 60 := by
  change Holds (Box.lit 60) _
  simpa using Holds.num 60

private lemma h74 : Holds 74 74 := by
  change Holds (Box.lit 74) _
  simpa using Holds.num 74

private lemma h100 : Holds 100 100 := by
  change Holds (Box.lit 100) _
  simpa using Holds.num 100

private lemma h1000 : Holds 1000 1000 := by
  change Holds (Box.lit 1000) _
  simpa using Holds.num 1000

theorem cone_bounds {s l v : ℝ} (hs : s ∈ Icc (15095/100000) (15778/100000))
    (hl : 0 < l) (hr : radial s l = 0) (hv : v ∈ Icc (0:ℝ) (37/1000)) :
    ConeBounds s v (ca s l) (cb s l) (cc s l) (ce s l) (cd s l) := by
  obtain ⟨t,ht,hs',hl',-⟩ := cover hs hl hr
  have h := List.all_eq_true.mp checked t ht
  simp only [test, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩ := h
  have hx := (hl'.mul hs'.neg).exp
  have hz := (hl'.mul ((Holds.two.mul (hs'.pow 2)).sub Holds.one)).exp
  have ha := ((hl'.pow 2).mul hx).add (hz.mul ((Holds.two.mul hl').add
    ((h8.mul (hl'.pow 2)).mul (hs'.pow 2))))
  have hb := ((hx.mul (hl'.pow 3)).div h3).sub (hz.mul (((h8.mul (hl'.pow 2)).mul hs').add
    (((h32.mul (hl'.pow 3)).mul (hs'.pow 3)).div h3)))
  have hc := (hx.mul (hl'.pow 4)).div h12
  have he := (hx.mul (hl'.pow 5)).div h60
  have hd := ((Holds.two.mul (hl'.pow 2)).mul (hl'.mul (hs'.pow 2)).exp).mul
    (Holds.one.sub ((hl'.mul (hs'.pow 2)).div h3))
  have hR := ((h4.mul hc).sub (Holds.two.mul hb)).sub ((h37.div h100).mul he)
  have hv' := Holds.input 0 (37*10^23) hv (by norm_num [S]) (by norm_num [S])
  exact ⟨ha.positive h₁, hb.positive h₂, hd.positive h₃, he.positive h₄, hR.positive h₅,
    (hc.sub ((h74.div h1000).mul he)).positive h₆,
    ((h3.mul hb).sub (h4.mul (ha.add (hR.mul hv')))).positive h₇,
    (((((h4.mul ha).sub (h6.mul hb)).add (Holds.two.mul hc)).add
      (hd.mul ((Holds.one.sub (Holds.two.mul hs')).pow 2))).add
      (hv'.mul ((h4.mul hR).sub (h10.mul he)))).positive h₈⟩

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N13
