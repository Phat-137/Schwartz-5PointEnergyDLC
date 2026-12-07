import FivePointMonotone.Solutions.Main.M3.Balance
import FivePointMonotone.TaskStatements.Main
import FivePointMonotone.Solutions.Orders.B03
import FivePointMonotone.Solutions.Orders.B05
import FivePointMonotone.Solutions.Orders.B04
import FivePointMonotone.Solutions.Orders.B07
import FivePointMonotone.Solutions.Orders.B08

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
theorem exclude_remaining (two : TwoFactorLift) (three : ThreeFactorLift) (expand : PrefixExpansion)
    (cov : Remaining) (f : ℝ → ℝ) (X : Config) (hx : Outsider f X) : False := by
  obtain ⟨π,q,hq,realize⟩ := Orders.b03 f X hx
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

theorem exclude (two : TwoFactorLift) (three : ThreeFactorLift) (expand : PrefixExpansion)
    (cov : Covered) (f : ℝ → ℝ) (X : Config) (hx : Outsider f X) : False :=
  exclude_remaining two three expand (fun q hq _ => cov q hq) f X hx

/-- Both cutoffs used in the two-factor program follow from the same
strict 3/16 bound. Use only the contact entry point of the two-factor proof. -/
theorem two : TwoFactorLift := by
  apply Orders.twoFactorLift_of_contact <;>
    intro f c X hf hp hx he i j hij <;>
    obtain ⟨n,hn,h⟩ := hp <;>
    exact (Foundation.ContactProof.local_contact hf ⟨n,by omega,h⟩ hx he i j hij).trans
      (by norm_num)

/-- At the mathematical interface one needs only one verified claim
per surviving order. No hypothesis on the file format occurs here. -/
theorem fromRemaining (two : TwoFactorLift) (three : ThreeFactorLift)
    (expand : PrefixExpansion) (cov : Remaining) : HighMinimumReduction := by
  intro f c hf hp
  have hp' : PositiveAtLeast 2 c := by obtain ⟨n,hle,h⟩ := hp; exact ⟨n,by omega,h⟩
  apply (classification_iff hf hp').mpr
  intro X hx
  by_contra h
  exact exclude_remaining two three expand cov f X ⟨hx,h,c,hf.2,hf.1,hp⟩

theorem fromClaims (two : TwoFactorLift) (three : ThreeFactorLift)
    (expand : PrefixExpansion) (cov : Covered) : HighMinimumReduction :=
  fromRemaining two three expand fun q hq _ => cov q hq

end Reduction

/-- The unspecialized form also works with any alternative lifts. -/
theorem m3_of (two : TwoFactorLift) (three : ThreeFactorLift) (expand : PrefixExpansion)
    {payloads : List String} (cov : CoverageBy payloads) : HighMinimumReduction :=
  Reduction.fromClaims two three expand (Reduction.covered cov)

theorem m3_of_claims (expand : PrefixExpansion) (cov : Reduction.Covered) :
    HighMinimumReduction :=
  Reduction.fromClaims Reduction.two Orders.b08 expand cov

theorem m3_remaining (expand : PrefixExpansion) (cov : Reduction.Remaining) :
    HighMinimumReduction :=
  Reduction.fromRemaining Reduction.two Orders.b08 expand cov

theorem m3_from_coverage (expand : PrefixExpansion) {payloads : List String}
    (cov : CoverageBy payloads) : HighMinimumReduction :=
  m3_of_claims expand (Reduction.covered cov)

/-- Once the Gram comparison is made, only the surviving representatives
need certificates. B07 supplies the expansion for either orientation. -/
theorem m3_of_remaining (cov : Reduction.Remaining) : HighMinimumReduction :=
  m3_remaining Orders.b07 cov

/-- A complete set of accepted witnesses also suffices, without reference
to the serialization or the partition of the input into batches. -/
theorem m3_of_checked (cov : Reduction.Covered) : HighMinimumReduction :=
  m3_of_claims Orders.b07 cov

end
end FivePointMonotone.Solutions.Main
