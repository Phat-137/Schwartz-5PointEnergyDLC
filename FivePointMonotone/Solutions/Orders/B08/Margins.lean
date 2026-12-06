import FivePointMonotone.Solutions.Orders.B08.Secants

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Geometry Rank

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
end FivePointMonotone.Solutions.Orders.Triple
