import FivePointMonotone.Solutions.Orders.B02.Gram
import FivePointMonotone.Solutions.Orders.B02.Domain

namespace FivePointMonotone.Solutions.Orders.Batches.Gram

open OrderCertificate

/- All two-factor witnesses without additional geometric inequalities.
The test uses the original signed weights, whether or not the model
also lists the (unused) stress rows. -/
def selected (ws : Array Witness) : List Witness :=
  ws.toList.filter fun w => !(w.model.three || w.model.geometry)

def Tested (w : Witness) : Prop :=
  (axes w.model.allowed).size ≤ 2^9 ∧
  w.multipliers.all (fun e => e.1 < 25) = true ∧ score w = true ∧
  w.claims.all (fun p => asymmetric (oriented p)) = true

def Part (ws : Array Witness) (n k : ℕ) : Prop :=
  (selected ws).length = n ∧ ((selected ws).map fun w => w.claims.size).sum = k ∧
  ∀ w ∈ selected ws, Tested w

theorem passes {ws : Array Witness} {n k : ℕ} (part : Part ws n k) (dom : InScope ws)
    (w : Witness) (hw : w ∈ ws.toList) (hs : (w.model.three || w.model.geometry) = false) :
    PositiveResidual w := by
  obtain ⟨b,u,h,a⟩ := part.2.2 w (List.mem_filter.mpr ⟨hw,by simp [hs]⟩)
  exact positive (by simpa using (Bool.or_eq_false_iff.mp hs).1) b u h a (dom w hw)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

local syntax "scan_diff " num " to " num : tactic
macro_rules
  | `(tactic| scan_diff $a:num to $b:num) => do
    let lo := a.getNat
    let hi := b.getNat
    if hi ≤ lo + 96 then
      `(tactic| decide +kernel)
    else
      let mid := Lean.Syntax.mkNumLit (toString ((lo+hi)/2))
      `(tactic| (refine combine (b := $mid) ?_ ?_; scan_diff $a to $mid; scan_diff $mid to $b))

local syntax "check_gram " num : tactic
macro_rules
  | `(tactic| check_gram $k:num) =>
    `(tactic| (refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
               refine different (n := $k) (by decide +kernel) ?_
               scan_diff 0 to $k))


theorem tested01 : Part batch01Witnesses 7 14 := by
  have list : selected batch01Witnesses =
    [batch01Witnesses[116]!, batch01Witnesses[117]!, batch01Witnesses[118]!, batch01Witnesses[119]!, batch01Witnesses[120]!,
      batch01Witnesses[121]!, batch01Witnesses[122]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 6
  · check_gram 1
  · check_gram 3
  · check_gram 1
  · check_gram 1
  · check_gram 1
  · check_gram 1

theorem tested02 : Part batch02Witnesses 7 13 := by
  have list : selected batch02Witnesses =
    [batch02Witnesses[116]!, batch02Witnesses[117]!, batch02Witnesses[118]!, batch02Witnesses[119]!, batch02Witnesses[120]!,
      batch02Witnesses[121]!, batch02Witnesses[122]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 5
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 1

theorem tested03 : Part batch03Witnesses 6 341 := by
  have list : selected batch03Witnesses =
    [batch03Witnesses[109]!, batch03Witnesses[118]!, batch03Witnesses[119]!, batch03Witnesses[120]!, batch03Witnesses[121]!,
      batch03Witnesses[122]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · check_gram 332
  · check_gram 4
  · check_gram 1
  · check_gram 1
  · check_gram 2
  · check_gram 1

theorem tested04 : Part batch04Witnesses 7 26 := by
  have list : selected batch04Witnesses =
    [batch04Witnesses[114]!, batch04Witnesses[118]!, batch04Witnesses[119]!, batch04Witnesses[120]!, batch04Witnesses[121]!,
      batch04Witnesses[122]!, batch04Witnesses[123]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 12
  · check_gram 7
  · check_gram 2
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 1

theorem tested05 : Part batch05Witnesses 8 38 := by
  have list : selected batch05Witnesses =
    [batch05Witnesses[114]!, batch05Witnesses[117]!, batch05Witnesses[118]!, batch05Witnesses[119]!, batch05Witnesses[120]!,
      batch05Witnesses[121]!, batch05Witnesses[122]!, batch05Witnesses[123]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 17
  · check_gram 12
  · check_gram 1
  · check_gram 4
  · check_gram 1
  · check_gram 1
  · check_gram 1
  · check_gram 1

theorem tested06 : Part batch06Witnesses 8 15 := by
  have list : selected batch06Witnesses =
    [batch06Witnesses[116]!, batch06Witnesses[117]!, batch06Witnesses[118]!, batch06Witnesses[119]!, batch06Witnesses[120]!,
      batch06Witnesses[121]!, batch06Witnesses[122]!, batch06Witnesses[123]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 4
  · check_gram 2
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 2

theorem tested07 : Part batch07Witnesses 6 2140 := by
  have list : selected batch07Witnesses =
    [batch07Witnesses[100]!, batch07Witnesses[118]!, batch07Witnesses[119]!, batch07Witnesses[120]!, batch07Witnesses[121]!,
      batch07Witnesses[122]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · check_gram 2131
  · check_gram 4
  · check_gram 1
  · check_gram 1
  · check_gram 2
  · check_gram 1

theorem tested08 : Part batch08Witnesses 9 844 := by
  have list : selected batch08Witnesses =
    [batch08Witnesses[105]!, batch08Witnesses[108]!, batch08Witnesses[117]!, batch08Witnesses[118]!, batch08Witnesses[119]!,
      batch08Witnesses[120]!, batch08Witnesses[121]!, batch08Witnesses[122]!, batch08Witnesses[123]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 450
  · check_gram 379
  · check_gram 6
  · check_gram 1
  · check_gram 4
  · check_gram 1
  · check_gram 1
  · check_gram 1
  · check_gram 1

theorem tested09 : Part batch09Witnesses 9 1074 := by
  have list : selected batch09Witnesses =
    [batch09Witnesses[106]!, batch09Witnesses[114]!, batch09Witnesses[117]!, batch09Witnesses[118]!, batch09Witnesses[119]!,
      batch09Witnesses[120]!, batch09Witnesses[121]!, batch09Witnesses[122]!, batch09Witnesses[123]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 1044
  · check_gram 20
  · check_gram 2
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 1

theorem tested10 : Part batch10Witnesses 7 47 := by
  have list : selected batch10Witnesses =
    [batch10Witnesses[114]!, batch10Witnesses[118]!, batch10Witnesses[119]!, batch10Witnesses[120]!, batch10Witnesses[121]!,
      batch10Witnesses[122]!, batch10Witnesses[123]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 36
  · check_gram 4
  · check_gram 2
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 1

theorem tested11 : Part batch11Witnesses 7 11 := by
  have list : selected batch11Witnesses =
    [batch11Witnesses[117]!, batch11Witnesses[118]!, batch11Witnesses[119]!, batch11Witnesses[120]!, batch11Witnesses[121]!,
      batch11Witnesses[122]!, batch11Witnesses[123]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 3
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 1

theorem tested12 : Part batch12Witnesses 7 14 := by
  have list : selected batch12Witnesses =
    [batch12Witnesses[117]!, batch12Witnesses[118]!, batch12Witnesses[119]!, batch12Witnesses[120]!, batch12Witnesses[121]!,
      batch12Witnesses[122]!, batch12Witnesses[123]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 6
  · check_gram 1
  · check_gram 3
  · check_gram 1
  · check_gram 1
  · check_gram 1
  · check_gram 1

theorem tested13 : Part batch13Witnesses 6 342 := by
  have list : selected batch13Witnesses =
    [batch13Witnesses[109]!, batch13Witnesses[118]!, batch13Witnesses[119]!, batch13Witnesses[120]!, batch13Witnesses[121]!,
      batch13Witnesses[122]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · check_gram 336
  · check_gram 1
  · check_gram 1
  · check_gram 1
  · check_gram 2
  · check_gram 1

theorem tested14 : Part batch14Witnesses 8 351 := by
  have list : selected batch14Witnesses =
    [batch14Witnesses[110]!, batch14Witnesses[112]!, batch14Witnesses[118]!, batch14Witnesses[119]!, batch14Witnesses[120]!,
      batch14Witnesses[121]!, batch14Witnesses[122]!, batch14Witnesses[123]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 272
  · check_gram 72
  · check_gram 1
  · check_gram 1
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 1

/-- The number of witnesses and the number of claims discharged here. -/
theorem counts : (batchParts.map fun ws => (selected ws).length).sum = 102 ∧
    (batchParts.map fun ws => ((selected ws).map fun w => w.claims.size).sum).sum = 5270 := by
  simp only [batchParts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    tested01.1,tested01.2.1,
    tested02.1,tested02.2.1,
    tested03.1,tested03.2.1,
    tested04.1,tested04.2.1,
    tested05.1,tested05.2.1,
    tested06.1,tested06.2.1,
    tested07.1,tested07.2.1,
    tested08.1,tested08.2.1,
    tested09.1,tested09.2.1,
    tested10.1,tested10.2.1,
    tested11.1,tested11.2.1,
    tested12.1,tested12.2.1,
    tested13.1,tested13.2.1,
    tested14.1,tested14.2.1]
  decide

theorem nongeometric : ∀ ws ∈ batchParts, ∀ w ∈ ws.toList,
    (w.model.three || w.model.geometry) = false → PositiveResidual w := by
  simp only [batchParts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨passes tested01 scope01,
    passes tested02 scope02,
    passes tested03 scope03,
    passes tested04 scope04,
    passes tested05 scope05,
    passes tested06 scope06,
    passes tested07 scope07,
    passes tested08 scope08,
    passes tested09 scope09,
    passes tested10 scope10,
    passes tested11 scope11,
    passes tested12 scope12,
    passes tested13 scope13,
    passes tested14 scope14⟩

def RemainingResiduals : Prop :=
  ∀ ws ∈ batchParts, ∀ w ∈ ws.toList,
    (w.model.three || w.model.geometry) = true → PositiveResidual w

theorem reduced : Residuals ↔ RemainingResiduals := by
  refine ⟨fun h ws hs w hw _ => h ws hs w hw,?_⟩
  intro h ws hs w hw
  cases e : (w.model.three || w.model.geometry) with
  | false => exact nongeometric ws hs w hw e
  | true => exact h ws hs w hw e

end FivePointMonotone.Solutions.Orders.Batches.Gram
