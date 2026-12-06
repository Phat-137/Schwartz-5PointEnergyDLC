import FivePointMonotone.Solutions.Orders.B08.Gaps
import FivePointMonotone.Solutions.Orders.B08.Convexity

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank

/-- Only this geometric input to the lift needs the contact estimate. -/
structure Bounds (f : ℝ → ℝ) (X : Config) : Prop where
  edge : ∀ e < 10, edgeInner X e ∈ interiorInterval
  positive : ∀ e < 10, 0 < deriv f (edgeInner X e)
  convex : StrictConvexOn ℝ interiorInterval (deriv f)
  contact : ∀ e < 10, edgeInner X e < 1/5

lemma bounds_of {f : ℝ → ℝ} {X : Config} {c : ℕ → ℝ} (hf : SeriesData f c)
    (hp : PositiveAtLeast 7 c) (hm : OutsideMinimum f X) (hc : ContactBound X (1/5)) :
    Bounds f X := by
  obtain ⟨n,hn,h⟩ := hp
  have hs := Foundation.f2.strictness _ _ hf ⟨n,by omega,h⟩
  have hi : ∀ e < 10, edgeInner X e ∈ interiorInterval :=
    fun _ he => Bisect.interior hs hm (ends he).1.ne
  exact ⟨hi,fun e he => (hs.2.2.2.2 _ (hi e he)).1,derivative_strict hf ⟨n,by omega,h⟩,
    fun _ he => hc _ _ (ends he).1.ne⟩

lemma separated {g : ℝ → ℝ} (h : StrictConvexOn ℝ interiorInterval g)
    {x y z w : ℝ} (hx : x ∈ interiorInterval) (hy : y ∈ interiorInterval)
    (hz : z ∈ interiorInterval) (hw : w ∈ interiorInterval)
    (hxy : x < y) (hyz : y ≤ z) (hzw : z < w) :
    (g y - g x) / (y - x) < (g w - g z) / (w - z) := by
  rcases hyz.eq_or_lt with rfl|hlt
  · exact h.slope_strict_mono_adjacent hx hw hxy hzw
  · exact (h.slope_strict_mono_adjacent hx hz hxy hlt).trans
      (h.slope_strict_mono_adjacent hy hw hlt hzw)

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)
namespace Lift
local notation "A" => scale (f := f) (X := X)

include L in
lemma scale_pos (B : Bounds f X) : 0 < A := by
  obtain ⟨e,he,hr⟩ := rank_hit L.levels (Nat.zero_le _)
  have hv := (L.vpos 0).mpr ⟨zero_mem q,by decide⟩
  rw [(L.lowest he hr).2] at hv
  exact (div_pos_iff_of_pos_left (B.positive e he)).mp hv

lemma gap_at {c : Mask} (hc : c ∈ chain q) (hn : c ≠ 0) (hf : c ≠ full) :
    ∃ i a b : ℕ, cut q (i+1) = c ∧ a < 10 ∧ b < 10 ∧ q[a]! = i ∧ q[b]! = i+1 ∧
      L.pre.h c = edgeInner X b - edgeInner X a ∧
      L.pre.v c = (deriv f (edgeInner X b) - deriv f (edgeInner X a)) / A := by
  obtain ⟨i,hi,rfl⟩ := active.mp hc
  cases i with
  | zero => exact (hn rfl).elim
  | succ i =>
    have h : i+1 ≤ q.foldl max 0 := by
      by_contra! hl
      rw [show i+1 = q.foldl max 0 + 1 by omega,last_cut L.levels] at hf
      contradiction
    obtain ⟨a,ha,ra⟩ := rank_hit L.levels (show i ≤ q.foldl max 0 by omega)
    obtain ⟨b,hb,rb⟩ := rank_hit L.levels h
    exact ⟨i,a,b,rfl,ha,hb,ra,rb,L.adjacent h ha ra hb rb⟩

lemma cross (B : Bounds f X) {c d : Mask} (hc : c ∈ chain q) (hd : d ∈ chain q)
    (hn : c ≠ 0) (hf : d ≠ full) (hlt : c < d) :
    L.pre.h d * L.pre.v c < L.pre.h c * L.pre.v d := by
  have top : c ≠ full := by
    obtain ⟨i,hi,rfl⟩ := active.mp hd
    have h := cut_mono q (show i ≤ q.foldl max 0 + 1 by omega)
    rw [last_cut L.levels] at h
    exact (hlt.trans_le h).ne
  obtain ⟨i,a,b,ci,ha,hb,ra,rb,ua,va⟩ := L.gap_at hc hn top
  obtain ⟨j,k,l,dj,hk,hl,rk,rl,uk,vk⟩ := L.gap_at hd (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hlt)) hf
  have hij : i < j := by
    by_contra! h
    have h' := cut_mono q (Nat.succ_le_succ h)
    rw [ci,dj] at h'
    exact (not_le.mpr hlt) h'
  have ab := (L.realises a ha b hb).mpr (by omega)
  have kl := (L.realises k hk l hl).mpr (by omega)
  have bk : edgeInner X b ≤ edgeInner X k := le_of_not_gt fun h => by
    have := (L.realises k hk b hb).mp h
    omega
  have s := separated B.convex (B.edge a ha) (B.edge b hb) (B.edge k hk) (B.edge l hl) ab bk kl
  rw [div_lt_div_iff₀ (sub_pos.mpr ab) (sub_pos.mpr kl)] at s
  rw [ua,va,uk,vk,← mul_div_assoc,← mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right (L.scale_pos B)).mpr (by linarith)

lemma weak_cross (B : Bounds f X) {c d : Mask} (hn : c ≠ 0) (hf : d ≠ full) (hlt : c < d) :
    L.pre.h d * L.pre.v c ≤ L.pre.h c * L.pre.v d := by
  rcases (L.pre.distanceSupport d).1.eq_or_lt with z|hd
  · rw [← z,zero_mul]
    exact mul_nonneg (L.pre.distanceSupport c).1 (L.pre.forceSupport d).1
  rcases (L.pre.forceSupport c).1.eq_or_lt with z|hc
  · rw [← z,mul_zero]
    exact mul_nonneg (L.pre.distanceSupport c).1 (L.pre.forceSupport d).1
  exact (L.cross B ((L.vpos c).mp hc).1 ((L.hpos d).mp hd) hn hf hlt).le

lemma contact (B : Bounds f X) : 4 < 5 * L.pre.h full ∧ L.pre.h full < 1 + 1 := by
  obtain ⟨e,he,hr⟩ := rank_hit L.levels le_rfl
  rw [L.highest he hr]
  constructor <;> linarith [B.contact e he,(B.edge e he).1]

end Lift

end
end FivePointMonotone.Solutions.Orders.Triple
