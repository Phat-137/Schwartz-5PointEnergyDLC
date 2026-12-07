import FivePointMonotone.Solutions.Orders.B08.Coordinates
import FivePointMonotone.Solutions.Foundation.F2
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank

/-! ## Strict convexity from a single Taylor coefficient -/

section
open FivePointMonotone.Solutions.Foundation Set

/-- Extract half of a single positive term. F-2 applies to the remainder
and makes its derivative convex. The extracted term supplies strictness. -/
theorem derivative_strict {f : ℝ → ℝ} {c : ℕ → ℝ} (hf : SeriesData f c)
    (hp : PositiveAtLeast 3 c) : StrictConvexOn ℝ interiorInterval (deriv f) := by
  obtain ⟨n,hn,hc⟩ := hp
  let a := c n / 2
  have ha : 0 < a := half_pos hc
  let g := fun t : ℝ => f t - a * (1+t)^n
  let d := fun k : ℕ => c k - if k = n then a else 0
  have hd : SeriesData g d := by
    constructor
    · intro t ht
      have h := (hf.1 t ht).sub (hasSum_ite_eq n (a * (1+t)^n))
      convert h using 1
      funext k
      by_cases hk : k = n <;> simp [d,hk,sub_mul]
    · intro k
      by_cases hk : k = n
      · subst k; simp [d,a]; linarith
      · simpa [d,hk] using hf.2 k
  have hs := f2.strictness _ _ hd ⟨n,by omega,by simp [d,a]; linarith⟩
  have hg : ConvexOn ℝ interiorInterval (deriv g) := by
    have h1 : ContDiffOn ℝ 2 (deriv g) interiorInterval :=
      hs.2.1.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have h2 : ContDiffOn ℝ 1 (deriv (deriv g)) interiorInterval :=
      h1.deriv_of_isOpen isOpen_Ioo (by norm_num)
    exact convexOn_of_deriv2_nonneg' (convex_Ioo _ _) (h1.differentiableOn (by norm_num))
      (h2.differentiableOn (by norm_num)) fun x hx => (hs.2.2.2.2 x hx).2.2
  have hpow : StrictConvexOn ℝ interiorInterval (fun t : ℝ => (a*n) * (1+t)^(n-1)) := by
    refine ⟨convex_Ioo _ _,?_⟩
    intro x hx y hy hxy u v hu hv huv
    have e := (strictConvexOn_pow (n := n-1) (by omega)).2
      (show 1+x ∈ Ici (0 : ℝ) from by rw [mem_Ici]; linarith [hx.1])
      (show 1+y ∈ Ici (0 : ℝ) from by rw [mem_Ici]; linarith [hy.1])
      (by exact fun h => hxy (add_left_cancel h)) hu hv huv
    simp only [smul_eq_mul] at e ⊢
    rw [show 1+(u*x+v*y) = u*(1+x)+v*(1+y) by linarith]
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    convert mul_lt_mul_of_pos_left e (mul_pos ha hn') using 1
    ring
  refine (hg.add_strictConvexOn hpow).congr ?_
  intro t ht
  have h1 := f2.strictness _ _ hf ⟨n,by omega,hc⟩
  have h2 := ((h1.2.1.differentiableOn (by norm_num) t ht).differentiableAt
    (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  have h3 : HasDerivAt (fun z : ℝ => 1 + z) 1 t := (hasDerivAt_id t).const_add 1
  have h4 := (h2.sub ((h3.pow n).const_mul a)).deriv
  change deriv g t + a*n * (1+t)^(n-1) = _
  change deriv g t = deriv f t - a * (n * (1+t)^(n-1) * 1) at h4
  rw [h4]
  ring

end

/-! ## Recovering gaps between successive levels -/

section
lemma cut_lt {q : RankOrder} (hs : sortedMasks (chain q) = true)
    {n k : ℕ} (hn : n < k) (hk : k < q.foldl max 0 + 2) : cut q n < cut q k := by
  have h := inc hs hn (by simpa [chain_eq] using hk)
  simpa [chain_eq,hk,hn.trans hk] using h

lemma rank_hit {q : RankOrder} (hs : sortedMasks (chain q) = true)
    {n : ℕ} (hn : n ≤ q.foldl max 0) : ∃ e < 10, q[e]! = n := by
  have h : cut q n < cut q (n+1) := cut_lt hs (by omega) (by omega)
  by_contra! he
  apply h.ne
  apply Nat.eq_of_testBit_eq
  intro e
  apply Bool.eq_iff_iff.mpr
  rw [cut_bit,cut_bit]
  have hn' : e < 10 → q[e]! ≠ n := he e
  omega

/-- Subtracting two adjacent tails picks out exactly one increment. -/
lemma isolate {l : List Mask} (hl : l.Nodup) {c : Mask} (hc : c ∈ l)
    (u : Mask → ℝ) (p r : Mask → Bool) (h : ∀ a ∈ l, p a = true ↔ a = c ∨ r a = true)
    (hr : r c ≠ true) :
    ((l.filter p).map u).sum = u c + ((l.filter r).map u).sum := by
  rw [← List.sum_toFinset u (hl.filter p),← List.sum_toFinset u (hl.filter r)]
  have hset : (l.filter p).toFinset = insert c (l.filter r).toFinset := by
    ext a
    by_cases ha : a ∈ l
    · simp [ha,h a ha]
    · have ne : a ≠ c := by rintro rfl; contradiction
      simp [ha,ne]
  rw [hset,Finset.sum_insert (by simp [hr])]

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)

namespace Lift
local notation "A" => scale (f := f) (X := X)

lemma gram_edge {e : ℕ} (he : e < 10) :
    (((chain q).toList.filter fun a => hasEdge a e).map L.pre.h).sum = 1 - edgeInner X e := by
  have h := L.gram _ _ (ends he).1.ne
  rw [(ends he).2,L.sum_h] at h
  exact h

lemma force_edge {e : ℕ} (he : e < 10) :
    (((chain q).toList.filter fun a => !hasEdge a e).map L.pre.v).sum =
      deriv f (edgeInner X e) / A := by
  have h := L.forces _ _ (ends he).1.ne
  rw [(ends he).2,L.sum_v] at h
  exact h

lemma adjacent {n e b : ℕ} (hn : n+1 ≤ q.foldl max 0)
    (he : e < 10) (hre : q[e]! = n) (hb : b < 10) (hrb : q[b]! = n+1) :
    L.pre.h (cut q (n+1)) = edgeInner X b - edgeInner X e ∧
    L.pre.v (cut q (n+1)) = (deriv f (edgeInner X b) - deriv f (edgeInner X e)) / A := by
  have hm : cut q (n+1) ∈ (chain q).toList := by simpa using (active (q := q) (c := cut q (n+1))).mpr ⟨n+1,by omega,rfl⟩
  have eq (k : ℕ) (hk : k < q.foldl max 0 + 2) : cut q k = cut q (n+1) ↔ k = n+1 := by
    refine ⟨fun h => ?_,fun h => by rw [h]⟩
    rcases lt_trichotomy k (n+1) with hl|hl|hl
    · exact ((cut_lt L.levels hl (by omega)).ne h).elim
    · exact hl
    · exact ((cut_lt L.levels hl hk).ne h.symm).elim
  constructor
  · have h := isolate L.uniq hm L.pre.h (fun a => hasEdge a e) (fun a => hasEdge a b)
      (by
        intro a ha
        obtain ⟨k,hk,rfl⟩ := active.mp (show a ∈ chain q by simpa using ha)
        simp only [hasEdge,cut_bit,eq k hk]
        omega)
      (by simp [hasEdge,cut_bit,hrb])
    rw [L.gram_edge he,L.gram_edge hb] at h
    linarith
  · have h := isolate L.uniq hm L.pre.v (fun a => !hasEdge a b) (fun a => !hasEdge a e)
      (by
        intro a ha
        obtain ⟨k,hk,rfl⟩ := active.mp (show a ∈ chain q by simpa using ha)
        have neg (i : ℕ) : (!hasEdge (cut q k) i) = true ↔ ¬ (i < 10 ∧ q[i]! < k) := by
          rw [← cut_bit]; unfold hasEdge; cases (cut q k).testBit i <;> simp
        rw [neg,neg,eq k hk]
        omega)
      (by simp [hasEdge,cut_bit,hre,he])
    rw [L.force_edge hb,L.force_edge he] at h
    rw [sub_div]
    linarith

lemma lowest {e : ℕ} (he : e < 10) (hr : q[e]! = 0) :
    ((m.allowed.toList.filter (· != 0)).map L.pre.h).sum = 1 - edgeInner X e ∧
    L.pre.v 0 = deriv f (edgeInner X e) / A := by
  have bit (a : Mask) (ha : a ∈ (chain q).toList) : hasEdge a e = (a != 0) := by
    obtain ⟨n,hn,rfl⟩ := active.mp (show a ∈ chain q by simpa using ha)
    cases n with
    | zero => simp [cut,hasEdge]
    | succ n =>
      have h := cut_lt L.levels (show 0 < n+1 by omega) hn
      rw [show cut q 0 = 0 from rfl] at h
      exact ((cut_bit q (n+1) e).mpr ⟨he,by omega⟩).trans (bne_iff_ne.mpr h.ne').symm
  constructor
  · rw [L.sum_h,← L.gram_edge he,List.filter_congr (fun a ha => (bit a ha).symm)]
  · have h := isolate L.uniq (show 0 ∈ (chain q).toList by simpa using zero_mem q) L.pre.v
      (fun a => !hasEdge a e) (fun _ => false) (by intro a ha; simp [bit a ha]) (by simp)
    rw [L.force_edge he] at h
    simpa using h.symm

lemma highest {e : ℕ} (he : e < 10) (hr : q[e]! = q.foldl max 0) :
    L.pre.h full = 1 - edgeInner X e := by
  have hf : full ∈ chain q := active.mpr ⟨_,by omega,last_cut L.levels⟩
  have h := isolate L.uniq (show full ∈ (chain q).toList by simpa using hf) L.pre.h (fun a => hasEdge a e)
    (fun _ => false) (by
      intro a ha
      obtain ⟨n,hn,rfl⟩ := active.mp (show a ∈ chain q by simpa using ha)
      simp only [hasEdge,cut_bit,hr,he,true_and,Bool.false_eq_true,or_false]
      by_cases hn' : n = q.foldl max 0 + 1
      · rw [hn',last_cut L.levels]; simp
      · have hl := cut_lt L.levels (show n < q.foldl max 0 + 1 by omega) (by omega)
        rw [last_cut L.levels] at hl
        exact iff_of_false (by omega) hl.ne) (by simp)
  rw [L.gram_edge he] at h
  simpa using h.symm

end Lift

end

/-! ## Slopes on disjoint intervals -/

section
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

/-! ## A common positive slack -/

section
/-- One common positive margin works for any finite family of strict rows,
also when the family is empty. -/
lemma uniform {α : Type} (xs : List α) (v : α → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ xs, 0 < v x → δ ≤ v x := by
  induction xs with
  | nil => exact ⟨1,one_pos,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,ha,h⟩ := ih
    by_cases hx : 0 < v x
    · refine ⟨min a (v x),lt_min ha hx,?_⟩
      intro t ht hp
      rcases List.mem_cons.mp ht with rfl|ht
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h t ht hp)
    · refine ⟨a,ha,?_⟩
      intro t ht hp
      rcases List.mem_cons.mp ht with rfl|ht
      · contradiction
      · exact h t ht hp

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)
namespace Lift

/-- The (0,1) Gram-kernel equation contains a positive leading term.
All the other nonzero minors in that column are negative. -/
lemma acute : L.pre.h full < 1 := by
  obtain ⟨e,he,hr⟩ := rank_hit L.levels le_rfl
  rw [L.highest he hr,sub_lt_self_iff]
  by_contra! hn
  have hmax (k : Vertex) (hk : 0 ≠ k) : ip X 0 k ≤ 0 := by
    have hb := edge_ok _ _ hk
    have h : q[edge 0 k]! ≤ q.foldl max 0 := by
      have hbit : (cut q (q.foldl max 0 + 1)).testBit (edge 0 k) = true := by
        rw [last_cut L.levels]
        change (2^10-1 : ℕ).testBit (edge 0 k) = true
        rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
        exact hb
      exact Nat.le_of_lt_succ ((cut_bit _ _ _).mp hbit).2
    rw [← edge_ip X 0 k hk]
    exact le_trans (le_of_not_gt fun hlt => (not_lt_of_ge h)
      (hr ▸ (L.realises _ he _ hb).mp hlt)) hn
  have h0 : 0 < ip X 0 0 * plucker L.gale.data 0 1 := by
    rw [show ip X 0 0 = 1 by simpa [L.pre.distanceEmpty] using L.pre.gram 0 0, one_mul]
    exact L.gale.positive _ _ (by decide)
  have hs : 0 < ∑ k, ip X 0 k * plucker L.gale.data k 1 := by
    refine Finset.sum_pos' ?_ ⟨0,Finset.mem_univ _,h0⟩
    intro k _
    by_cases hk : k = 0
    · subst k; exact h0.le
    by_cases h1 : k = 1
    · subst k; simp [plucker,mul_comm]
    apply mul_nonneg_of_nonpos_of_nonpos (hmax _ (Ne.symm hk))
    have hp := L.gale.positive 1 k ((by decide : ∀ i : Vertex, i ≠ 0 → i ≠ 1 → 1 < i) k hk h1)
    rw [show plucker L.gale.data k 1 = -plucker L.gale.data 1 k by unfold plucker; ring]
    exact neg_nonpos.mpr hp.le
  rw [L.gale.gramKernel] at hs
  exact lt_irrefl _ hs

lemma width (B : Bounds f X) :
    ((m.allowed.toList.filter (· != 0)).map L.pre.h).sum < 2 := by
  obtain ⟨e,he,hr⟩ := rank_hit L.levels (Nat.zero_le _)
  rw [(L.lowest he hr).1]
  linarith [(B.edge e he).1]

def diff (c d : Mask) (e : Edge) := L.coord c e d - L.coord d e c
def cap (d : Mask) (e : Edge) := 5 * L.coord full e d - 4 * L.coord 0 e d

lemma factor (c d : Mask) (e : Edge) :
    L.diff c d e = (L.pre.h c * L.pre.v d - L.pre.h d * L.pre.v c) * L.P e := by
  unfold diff coord
  ring

lemma margin (B : Bounds f X) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ a, m.strong = some a → ∀ d ∈ proper m.allowed, ∀ e < 10,
        δ ≤ L.cap d e ∧ ∀ c ∈ proper m.allowed, c ≠ 0 → c < d → δ ≤ L.diff c d e := by
  let ds := (proper m.allowed).toList
  let es := List.range 10
  obtain ⟨x,hx,h1⟩ := uniform (ds.product es) (fun t => L.cap t.1 t.2)
  obtain ⟨y,hy,h2⟩ := uniform (ds.product (ds.product es)) (fun t => L.diff t.1 t.2.1 t.2.2)
  refine ⟨min x y,lt_min hx hy,?_⟩
  intro a ha d hd e he
  have hq := L.strong a ha
  have hmem {k} (hk : k ∈ proper m.allowed) : k ∈ chain q ∧ k ≠ full := by
    rw [hq]
    simpa [proper] using hk
  have hde : (d,e) ∈ ds.product es := by simp [ds,es,hd,he]
  constructor
  · refine (min_le_left _ _).trans (h1 (d,e) hde ?_)
    have h := mul_pos (mul_pos (sub_pos.mpr (L.contact B).1) (L.p_pos he))
      ((L.vpos d).mpr (hmem hd))
    change 0 < L.cap d e
    unfold cap coord
    rw [L.pre.distanceEmpty]
    convert h using 1
    ring
  · intro c hc hn hlt
    refine (min_le_right _ _).trans (h2 (c,d,e) (by simp [ds,es,hc,hd,he]) ?_)
    rw [L.factor]
    exact mul_pos (sub_pos.mpr (L.cross B (hmem hc).1 (hmem hd).1 hn (hmem hd).2 hlt)) (L.p_pos he)

end Lift

end

/-! ## Weak and strict comparison rows -/

section
def later (i n : ℕ) := List.range' (i+1) (n-(i+1))

lemma later_iff {i n j : ℕ} : j ∈ later i n ↔ i < j ∧ j < n := by
  simp only [later,List.mem_range'_1]
  omega

def eachPair (ms : Array Mask) (init : Array Row) (step : Array Row → Mask → Mask → Array Row) :=
  let ds := proper ms
  (List.range ds.size).foldl (fun rs i =>
    let c := ds[i]!
    if c != 0 then (later i ds.size).foldl (fun rs j => step rs c ds[j]!) rs else rs) init

lemma eachPair_ok {ms : Array Mask} (hs : sortedMasks ms = true) {p : Row → Prop}
    {init : Array Row} (hi : validRows p init) (step : Array Row → Mask → Mask → Array Row)
    (h : ∀ rs, validRows p rs → ∀ c ∈ proper ms, ∀ d ∈ proper ms, c ≠ 0 → c < d →
      validRows p (step rs c d)) : validRows p (eachPair ms init step) := by
  refine preserve _ _ _ ?_ hi
  intro rs hr i hix
  have hi' := List.mem_range.mp hix
  dsimp only
  split
  · rename_i hc
    refine preserve _ _ _ ?_ hr
    intro rows h' j hj
    obtain ⟨hij,hj'⟩ := later_iff.mp hj
    exact h _ h' _ (by rw [getElem!_pos (proper ms) i hi']; exact Array.getElem_mem _)
      _ (by rw [getElem!_pos (proper ms) j hj']; exact Array.getElem_mem _)
      (bne_iff_ne.mp hc) (proper_inc hs hij hj')
  · exact hr

def compareRow (ms : Array Mask) (c d : Mask) (e : Edge) :=
  put ms (put ms #[] c e d 1) d e c (-1)

def weakRows (ms : Array Mask) (init : Array Row) :=
  eachPair ms init (fun rs c d => if subset c d then
    (List.range 10).foldl (fun rs e => addRow rs (compareRow ms c d e)) rs else rs)

def withSlack (ms : Array Mask) (r : Row) := r.push ((blocks (nested ms)).size,-1)

def capRows (ms : Array Mask) (init : Array Row) :=
  (List.range 10).foldl (fun rs e => (proper ms).foldl (fun rs d =>
    rs.push (withSlack ms (put ms (put ms #[] full e d 5) 0 e d (-4)))) rs) init

def strongRows (ms : Array Mask) (init : Array Row) :=
  eachPair ms (capRows ms init) (fun rs c d => (List.range 10).foldl
    (fun rs e => rs.push (withSlack ms (compareRow ms c d e))) rs)

variable {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} (L : Lift f X q m)
namespace Lift

def inequalities (δ : ℝ) := validRows (fun r => 0 ≤ rowValue r (L.point δ))

lemma eval_compare (δ : ℝ) (c d : Mask) {e : ℕ} (he : e < 10) :
    rowValue (compareRow m.allowed c d e) (L.point δ) = L.diff c d e := by
  rw [compareRow,L.eval_put _ _ _ he,L.eval_put _ _ _ he,val_empty]
  simp [diff,sub_eq_add_neg]

lemma weakRows_ok (B : Bounds f X) (δ : ℝ) {rs : Array Row} (h : L.inequalities δ rs) :
    L.inequalities δ (weakRows m.allowed rs) := by
  refine eachPair_ok L.sorted h _ ?_
  intro rows hr c _ d hd hn hlt
  split
  · refine preserve _ _ _ ?_ hr
    intro rows hr e he
    apply added hr
    have he' := List.mem_range.mp he
    have hf : d ≠ full := bne_iff_ne.mp (Array.mem_filter.mp hd).2
    rw [L.eval_compare _ _ _ he',L.factor]
    exact mul_nonneg (sub_nonneg.mpr (L.weak_cross B hn hf hlt)) (L.p_pos he').le
  · exact hr

def Room (δ : ℝ) : Prop :=
  ∀ a, m.strong = some a → ∀ d ∈ proper m.allowed, ∀ e < 10,
    δ ≤ L.cap d e ∧ ∀ c ∈ proper m.allowed, c ≠ 0 → c < d → δ ≤ L.diff c d e

lemma strongRows_ok {δ : ℝ} (room : L.Room δ) {a : ℕ} (ha : m.strong = some a)
    {rs : Array Row} (h : L.inequalities δ rs) : L.inequalities δ (strongRows m.allowed rs) := by
  have hcap : L.inequalities δ (capRows m.allowed rs) := by
    refine preserve _ _ _ ?_ h
    intro rows hr e he
    have he' := List.mem_range.mp he
    refine preserveA _ _ _ ?_ hr
    intro rows hr d hd
    apply inserted hr
    rw [withSlack,Sparse.push,L.slack,L.eval_put _ _ _ he',L.eval_put _ _ _ he',val_empty]
    have hh := (room a ha d hd e he').1
    unfold cap at hh
    norm_num
    linarith
  refine eachPair_ok L.sorted hcap _ ?_
  intro rows hr c hc d hd hn hlt
  refine preserve _ _ _ ?_ hr
  intro rows hr e he
  have he' := List.mem_range.mp he
  apply inserted hr
  rw [withSlack,Sparse.push,L.slack,L.eval_compare _ _ _ he']
  norm_num
  linarith [(room a ha d hd e he').2 c hc hn hlt]

end Lift

end

end
end FivePointMonotone.Solutions.Orders.Triple
