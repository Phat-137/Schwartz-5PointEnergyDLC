import FivePointMonotone.Solutions.Main.M3.Balance
import FivePointMonotone.TaskStatements.Main
import FivePointMonotone.TaskStatements.Coverage
import FivePointMonotone.Solutions.Orders.B05
import FivePointMonotone.Solutions.Orders.B07
import FivePointMonotone.Solutions.Geometry.G12

namespace FivePointMonotone.Solutions.Main
open FivePointMonotone.Main FivePointMonotone.Foundation FivePointMonotone.Geometry
open FivePointMonotone.OrderCertificate FivePointMonotone.Solutions.Geometry
noncomputable section

namespace Reduction

/-- The geometric part is independent of the certificate. It only needs
one nonlinear term, and retains every tied depth minimizer. -/
theorem classification_iff {f : ℝ → ℝ} {c : ℕ → ℝ} (hf : SeriesData f c)
    (hp : PositiveAtLeast 2 c) :
    HighClassification f ↔ ∀ X, IsMinimizer f X → InFamily X := by
  constructor
  · intro h X hx
    obtain ⟨a,b,hm,he⟩ := (h.2.2 X hx.1).mp hx
    exact ⟨a,b,hm.1,he⟩
  intro all
  have in_family {X : Config} (hx : IsMinimizer f X) :
      ∃ a b, FamilyMinimizer f a b ∧ Congruent X (depthConfig a b) := by
    obtain ⟨a,b,hd,he⟩ := all X hx
    refine ⟨a,b,⟨hd,?_⟩,he⟩
    intro u v huv
    rw [← MirrorClass.eval f hd,← Foundation.f1.congruentEnergy f _ _ he,
      ← MirrorClass.eval f huv]
    exact hx.2 _ (MirrorClass.valid huv)
  obtain ⟨Y,hy⟩ := (Foundation.seriesMinima hf).2
  obtain ⟨a,b,hm,he⟩ := in_family hy
  refine ⟨⟨a,b,hm⟩,?_,?_⟩
  · intro u v huv
    obtain ⟨hl,hr⟩ := g8.boundary f c u v hf hp huv
    obtain ⟨hu,huv,hv⟩ := huv.1
    rcases hu.eq_or_lt with h | h
    · exact Or.inl ⟨h.symm,hl h.symm⟩
    have hv' := lt_of_le_of_ne hv (fun e => h.ne' (hr e))
    rcases huv.eq_or_lt with e | e
    · exact Or.inr (Or.inl ⟨h,e,hv'⟩)
    · exact Or.inr (Or.inr ⟨h,e,hv'⟩)
  · intro X hx
    refine ⟨in_family,?_⟩
    rintro ⟨u,v,hm',he'⟩
    refine ⟨hx,fun Z hz => le_trans ?_ (hy.2 Z hz)⟩
    rw [Foundation.f1.congruentEnergy f _ _ he', MirrorClass.eval f hm'.1,
      Foundation.f1.congruentEnergy f _ _ he, MirrorClass.eval f hm.1]
    exact hm'.2 a b hm.1

/-- Only the existence of one checked claim per eligible representative
is used below. The witness may request either direction. -/
def Covered : Prop :=
  ∀ q, eligible q = true → ∃ w : Witness, approvedModel w.model = true ∧
    checkWitness w = true ∧ ∃ a ∈ w.claims.toList, a.ranks = q

/-- One needs witnesses only for orders that survive the Gram comparison. -/
def Remaining : Prop :=
  ∀ q, eligible q = true → Balance.ruledOut q = false →
    ∃ w : Witness, approvedModel w.model = true ∧
      checkWitness w = true ∧ ∃ a ∈ w.claims.toList, a.ranks = q

/-- Restrict the original coverage predicate without changing either the
packets or the witness checker. The Boolean records the result of the
Gram comparison on the unoriented representative. -/
def Slice (parts : List (Array Witness)) (rejected : Bool) : Prop :=
  ∀ q, eligible q = true → Balance.ruledOut q = rejected →
    ∃ ws ∈ parts, ∃ w ∈ ws.toList, approvedModel w.model = true ∧
      checkWitness w = true ∧ ∃ c ∈ w.claims.toList, c.ranks = q

/-- The two slices must refer to *the same* decoded packets. In particular,
a geometric exclusion alone does not prove a statement about file contents. -/
theorem split_coverage (payloads : List String) :
    CoverageBy payloads ↔ ∃ parts : List (Array Witness),
      payloads.map decodeBatch = parts.map Except.ok ∧ Slice parts false ∧ Slice parts true := by
  constructor
  · rintro ⟨parts,read,all⟩
    exact ⟨parts,read,fun q h _ => all q h,fun q h _ => all q h⟩
  · rintro ⟨parts,read,keep,drop⟩
    refine ⟨parts,read,?_⟩
    intro q h
    cases e : Balance.ruledOut q with
    | false => exact keep q h e
    | true => exact drop q h e

theorem from_slice {parts : List (Array Witness)} (h : Slice parts false) : Remaining := by
  intro q hq keep
  obtain ⟨_,_,w,_,hw⟩ := h q hq keep
  exact ⟨w,hw⟩

theorem covered {payloads : List String} (hc : CoverageBy payloads) : Covered := by
  obtain ⟨_,_,h⟩ := hc
  intro q hq
  obtain ⟨_,_,w,_,hm,hw,ha⟩ := h q hq
  exact ⟨w,hm,hw,ha⟩

lemma increments (expand : PrefixExpansion) {f : ℝ → ℝ} {X : Config} {q : RankOrder}
    (hd : StrictAnalytic f) (hm : OutsideMinimum f X) (hr : Realizes X q)
    (hvalid : validRank q = true) : Nonempty (PrefixData (deriv f) X q) := by
  apply expand _ _ _ hm.1.1 hr hvalid _ (Neighbors.force_increasing hd)
  intro e he
  have off : ∀ k : Fin 10, edges[k.val]!.1 % 5 ≠ edges[k.val]!.2 % 5 := by decide
  have ht : edgeInner X e ∈ interiorInterval :=
    Bisect.interior hd hm (fun eq => off ⟨e,he⟩ (congrArg Fin.val eq))
  exact ⟨ht,(hd.2.2.2.2 _ ht).1⟩

/-- Use the original orientation for the Gram test and the exact orientation
selected by the witness when applying integer soundness. -/
theorem exclude_remaining (geo : GeometricAdmissibility)
    (two : TwoFactorLift) (three : ThreeFactorLift) (expand : PrefixExpansion)
    (cov : Remaining) (f : ℝ → ℝ) (X : Config) (hx : Outsider f X) : False := by
  obtain ⟨π,q,hq,realize⟩ := geo f X hx
  obtain ⟨hr₀,hm₀,⟨d₀⟩⟩ := realize false
  have keep : Balance.ruledOut q = false := Balance.survives hm₀.1.1 hr₀ d₀
  obtain ⟨w,hw,hcheck,a,ha,rfl⟩ := cov q hq keep
  obtain ⟨hs,impossible⟩ := Orders.b05 w hw hcheck a ha
  obtain ⟨hr,hm,⟨d⟩⟩ := realize a.reversed
  obtain ⟨c,hn,ht,hp⟩ := hx.2.2
  have hf : SeriesData f c := ⟨ht,hn⟩
  have hp' : PositiveAtLeast 2 c := by obtain ⟨n,hle,h⟩ := hp; exact ⟨n,by omega,h⟩
  have hv : validRank (oriented a) = true := by
    simp only [supportedClaim,Bool.and_eq_true] at hs
    exact hs.1.1
  obtain ⟨p⟩ := increments expand (Foundation.f2.strictness _ _ hf hp') hm hr hv
  cases h : w.model.three with
  | false =>
    obtain ⟨y,hy⟩ := two _ _ _ _ hf hp hm d hr p _ hw hs h
    exact impossible y (by simpa [buildSystem,h] using hy)
  | true =>
    obtain ⟨y,hy⟩ := three _ _ _ _ hf hp hm d hr p _ hw hs h
    exact impossible y (by simpa [buildSystem,h] using hy)

theorem exclude (geo : GeometricAdmissibility)
    (two : TwoFactorLift) (three : ThreeFactorLift) (expand : PrefixExpansion)
    (cov : Covered) (f : ℝ → ℝ) (X : Config) (hx : Outsider f X) : False :=
  exclude_remaining geo two three expand (fun q hq _ => cov q hq) f X hx

/-- At the mathematical interface one needs only one verified claim
per surviving order. No hypothesis on the file format occurs here. -/
theorem fromRemaining (geo : GeometricAdmissibility)
    (two : TwoFactorLift) (three : ThreeFactorLift)
    (expand : PrefixExpansion) (cov : Remaining) : HighMinimumReduction := by
  intro f c hf hp
  have hp' : PositiveAtLeast 2 c := by obtain ⟨n,hle,h⟩ := hp; exact ⟨n,by omega,h⟩
  apply (classification_iff hf hp').mpr
  intro X hx
  by_contra h
  exact exclude_remaining geo two three expand cov f X ⟨hx,h,c,hf.2,hf.1,hp⟩

theorem fromClaims (geo : GeometricAdmissibility)
    (two : TwoFactorLift) (three : ThreeFactorLift)
    (expand : PrefixExpansion) (cov : Covered) : HighMinimumReduction :=
  fromRemaining geo two three expand fun q hq _ => cov q hq

end Reduction

/-- The unspecialized form also works with any alternative lifts. -/
theorem m3_of (geo : GeometricAdmissibility)
    (two : TwoFactorLift) (three : ThreeFactorLift) (expand : PrefixExpansion)
    {payloads : List String} (cov : CoverageBy payloads) : HighMinimumReduction :=
  Reduction.fromClaims geo two three expand (Reduction.covered cov)

/-- The registered conditional statement uses the complete original coverage.
The Gram comparison is internal to the proof and changes no input. -/
theorem m3_conditional (geo : GeometricAdmissibility) (two : TwoFactorLift)
    (coverage : CoverageComplete) (three : ThreeFactorLift) : HighMinimumReduction :=
  m3_of geo two three Orders.b07 (payloads := coveragePayloads) coverage

end
end FivePointMonotone.Solutions.Main
