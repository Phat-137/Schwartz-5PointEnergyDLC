import FivePointMonotone.Solutions.Orders.B01.Decimal

namespace FivePointMonotone.Solutions.Orders

open OrderCertificate

namespace Enumeration

open Bitmap

theorem raw_length : raw.length = 38829 := Bitmap.length

/-- Count set bits by bisection. The two recursive arguments are disjoint
blocks of equal width. Bits above the prescribed width are ignored. -/
def pop : ℕ → ℕ → ℕ
  | 0, m => m &&& 1
  | n+1, m =>
    let k := 2^n
    pop n (m &&& Bitmap.mask k) + pop n (m >>> k)

lemma pop_eq (n m : ℕ) : pop n m = (List.range (2^n)).countP m.testBit := by
  induction n generalizing m with
  | zero =>
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
      simp [pop,h]
  | succ n ih =>
    rw [pop,show 2^(n+1) = 2^n + 2^n by rw [pow_succ,Nat.mul_two],
      List.range_add,List.countP_append,List.countP_map]
    simp only [ih]
    congr 1
    · apply List.countP_congr
      intro i hi
      simp [List.mem_range.mp hi]
    · apply List.countP_congr
      intro i _
      simp

lemma pop_accepted : pop 16 accepted = (raw.filter eligible).length := by
  have le : raw.length ≤ 2^16 := by rw [raw_length]; decide
  have htail : ((List.range (2^16 - raw.length)).map (raw.length + ·)).countP
      accepted.testBit = 0 := by
    rw [List.countP_eq_zero]
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    have no : wide.testBit (raw.length + i) = false := by simp [wide,packed_spec.len]
    simp only [accepted,Nat.testBit_and,no,Bool.false_and,Bool.false_eq_true,not_false_eq_true]
  rw [pop_eq,← Nat.add_sub_of_le le,List.range_add,List.countP_append,htail,Nat.add_zero,
    ← List.countP_eq_length_filter]
  have vals : (List.range raw.length).map (fun i => raw[i]!) = raw := by
    apply List.ext_getElem
    · simp
    · intro i _ hi
      simp [hi]
  conv_rhs => arg 2; rw [← vals]
  rw [List.countP_map]
  apply List.countP_congr
  intro i hi
  have h := List.mem_range.mp hi
  simp only [Function.comp_apply,getElem!_pos raw i h,accepted_bit h]

set_option maxHeartbeats 6000000 in
private theorem population : pop 16 accepted = 15850 := by decide +kernel

/-- This number is computed from the comparisons alone, without loading
any candidate keys into the enumeration or its proof. -/
theorem canonical_length : canonical.length = 15850 :=
  (List.mergeSort_perm _ _).length_eq.trans (pop_accepted.symm.trans population)

namespace Decimal

/-- The actual quoted orders satisfy the full mathematical specification. -/
theorem specification : registered.Nodup ∧ registered.length = 15850 ∧
    ∀ q : RankOrder, eligible q = true ↔ q ∈ registered :=
  ⟨listed.nodup_iff.mpr nodup,listed.length_eq.trans canonical_length,
    fun q => (exact_keys q).trans listed.mem_iff.symm⟩

end Decimal

end Enumeration

/-- The only remaining input is the readback of the file, up to permutation. -/
theorem b01_iff : EnumerationComplete ↔
    ∃ qs, decodeIndex candidateText = .ok qs ∧ qs.Perm Enumeration.canonical := by
  constructor
  · rintro ⟨qs,hread,hn,_,h⟩
    refine ⟨qs,hread,(List.perm_ext_iff_of_nodup hn Enumeration.nodup).mpr ?_⟩
    exact fun q => (h q).symm.trans (Enumeration.exact_keys q)
  · rintro ⟨qs,hread,hp⟩
    refine ⟨qs,hread,hp.nodup_iff.mpr Enumeration.nodup,
      hp.length_eq.trans Enumeration.canonical_length,?_⟩
    exact fun q => (Enumeration.exact_keys q).trans hp.mem_iff.symm

theorem b01_of (read : decodeIndex candidateText = .ok Enumeration.canonical) :
    EnumerationComplete := b01_iff.mpr ⟨_,read,List.Perm.refl _⟩

/-- At the file interface, only the parser equation remains. The order in
which the rows are enumerated is irrelevant. -/
theorem b01_from_registered (read : decodeIndex candidateText = .ok Enumeration.Decimal.registered) :
    EnumerationComplete := b01_iff.mpr ⟨_,read,Enumeration.Decimal.listed⟩

end FivePointMonotone.Solutions.Orders
