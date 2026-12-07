import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.Solutions.Orders.Rank
open FivePointMonotone.OrderCertificate

def step (q : RankOrder) (n c : ℕ) : ℕ :=
  (List.range 10).foldl (fun b e => if q[e]! = n then b ||| (1 <<< e) else b) c

def cut (q : RankOrder) : ℕ → Mask
  | 0 => 0
  | n+1 => step q n (cut q n)

lemma step_bit (q : RankOrder) (n c i : ℕ) :
    (step q n c).testBit i = true ↔ c.testBit i = true ∨ i < 10 ∧ q[i]! = n := by
  suffices aux : ∀ (l : List ℕ) (a : ℕ),
      (l.foldl (fun b e => if q[e]! = n then b ||| (1 <<< e) else b) a).testBit i = true ↔
        a.testBit i = true ∨ i ∈ l ∧ q[i]! = n by
    simpa [step] using aux (List.range 10) c
  intro l
  induction l with
  | nil => simp
  | cons e l ih =>
    intro a
    rw [List.foldl_cons,ih,List.mem_cons]
    by_cases he : q[e]! = n
    · simp only [he, ↓reduceIte, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq]
      grind
    · rw [ite_eq_right he]
      grind

theorem cut_bit (q : RankOrder) (n i : ℕ) :
    (cut q n).testBit i = true ↔ i < 10 ∧ q[i]! < n := by
  induction n with
  | zero => simp [cut]
  | succ n ih =>
    rw [cut,step_bit,ih]
    omega

/-- Both imperative loops compute the list of successive strict sublevel sets.
This identity does not need a size bound, a rank bound or absence of gaps. -/
theorem chain_eq (q : RankOrder) :
    chain q = ((List.range (q.foldl max 0 + 2)).map (cut q)).toArray := by
  have branch (p : Prop) [Decidable p] (a b : ℕ) :
      (if p then (pure (ForInStep.yield a) : Id (ForInStep ℕ)) else pure (ForInStep.yield b)) =
        pure (ForInStep.yield (if p then a else b)) := by split <;> rfl
  have iter (n : ℕ) :
      (List.range n).foldl (fun z : Array ℕ × ℕ => fun a =>
        let c := step q a z.2
        (z.1.push c,c)) (#[0],0) = (((List.range (n+1)).map (cut q)).toArray,cut q n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,ih,List.range_succ (n := n+1)]
      simp [cut]
  have h := congrArg Prod.fst (iter (q.foldl max 0 + 1))
  simpa [chain,branch,← List.range_eq_range',List.idRun_foldlM,step] using h

end FivePointMonotone.Solutions.Orders.Rank
