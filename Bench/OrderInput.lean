import FivePointMonotone.TaskStatements.Coverage
import FivePointMonotone.Verification.TaskAudit

/-!
A migration experiment for B01, B02 and B06. Run from the repository root
with `lake env lean Bench/OrderInput.lean` after building the Coverage and TaskAudit modules.

The current JSON parser is opaque to the kernel even on the empty array.
Move parsing to *input elaboration* and quote only data, never a checker result.
The mathematical obligations below are exactly the ones left after decoding.
This changes where the input is specified. It does not establish a theorem
about the behaviour of Lean's executable JSON parser.
-/

namespace OrderInput
open Lean FivePointMonotone FivePointMonotone.OrderCertificate

def IndexSpec (qs : List RankOrder) : Prop :=
  qs.Nodup ∧ qs.length = 15850 ∧ ∀ q, eligible q = true ↔ q ∈ qs

def BatchSpec (ws : Array Witness) (n k : ℕ) : Prop :=
  ws.size = n ∧ (ws.toList.map fun w => w.claims.size).sum = k ∧
    ∀ w ∈ ws.toList, approvedModel w.model = true ∧ checkWitness w = true

def CoverageSpec (parts : List (Array Witness)) : Prop :=
  ∀ q, eligible q = true →
    ∃ ws ∈ parts, ∃ w ∈ ws.toList, approvedModel w.model = true ∧
      checkWitness w = true ∧ ∃ c ∈ w.claims.toList, c.ranks = q

theorem index_iff {qs} (h : decodeIndex candidateText = .ok qs) :
    EnumerationComplete ↔ IndexSpec qs := by
  simp [EnumerationComplete,h,IndexSpec]

theorem batch_iff {s ws} (h : decodeBatch s = .ok ws) (n k : ℕ) :
    BatchAcceptance s n k ↔ BatchSpec ws n k := by
  simp [BatchAcceptance,h,BatchSpec]

theorem coverage_iff {ss parts} (h : List.map decodeBatch ss = List.map Except.ok parts) :
    CoverageBy ss ↔ CoverageSpec parts := by
  have hi : Function.Injective (Except.ok : Array Witness → Except String (Array Witness)) :=
    fun _ _ e => by cases e; rfl
  have hm := List.map_injective_iff.mpr hi
  constructor
  · rintro ⟨ps,hps,hc⟩
    exact hm (hps.symm.trans h) ▸ (show CoverageSpec ps from hc)
  · exact fun hc => ⟨parts,h,hc⟩

/- Exact spelling of the fixed files. In particular, ordinary JSON object
equality would forget field order, and a list of naturals forgets leading
zeroes. The index ends in CRLF. All fourteen packets end in LF. -/
namespace Wire

def array {α : Type} (f : α → String) (xs : Array α) : String :=
  "[" ++ String.intercalate "," (xs.toList.map f) ++ "]"

def opt {α : Type} (f : α → String) (a : Option α) : String :=
  (a.map f).getD "null"

def quoted (s : String) : String := (Json.str s).compress

def keyText (qs : List RankOrder) : String :=
  array (fun q => quoted (String.join (q.toList.map toString))) qs.toArray ++ "\r\n"

def model (m : Model) : String :=
  "{\"allowed\":" ++ array toString m.allowed ++
  ",\"three\":" ++ toString m.three ++ ",\"geometry\":" ++ toString m.geometry ++
  ",\"gramOnly\":" ++ toString m.gramOnly ++
  ",\"contactNumerator\":" ++ toString m.contactNumerator ++
  ",\"contactDenominator\":" ++ toString m.contactDenominator ++
  ",\"fixed\":" ++ opt (array toString) m.fixed ++
  ",\"strong\":" ++ opt toString m.strong ++ "}"

def claim (p : Claim) : String :=
  "{\"ranks\":" ++ array toString p.ranks ++ ",\"reversed\":" ++ toString p.reversed ++ "}"

def witness (w : Witness) : String :=
  "{\"name\":" ++ quoted w.name ++ ",\"model\":" ++ model w.model ++
  ",\"multipliers\":" ++ array (fun (i,k) => "[" ++ toString i ++ "," ++ toString k ++ "]")
    w.multipliers ++ ",\"claims\":" ++ array claim w.claims ++ "}"

def packetText (ws : Array Witness) : String := array witness ws ++ "\n"

/-- The two executable checks are input diagnostics only. They return
data, never propositions, checker booleans or a proof of a parser equation. -/
def readKeys (s : String) : Except String (List RankOrder) :=
  match decodeIndex s with
  | .error e => .error e
  | .ok qs => if keyText qs == s then .ok qs else .error "candidate bytes changed in round trip"

def readPacket (s : String) : Except String (Array Witness) :=
  match decodeBatch s with
  | .error e => .error e
  | .ok ws => if packetText ws == s then .ok ws else .error "witness bytes changed in round trip"

def report : IO Unit := do
  let keys ← IO.ofExcept (readKeys candidateText)
  unless (← IO.FS.readBinFile "Tasks/Data/order_keys.json") == candidateText.toUTF8 do
    throw (IO.userError "included index differs from disk")
  IO.println s!"{keys.length} keys, {candidateText.utf8ByteSize} bytes"
  let mut bytes := 0
  let mut rows := 0
  let mut terms := 0
  let mut claims := 0
  for (s,i) in coveragePayloads.zipIdx 1 do
    let ws ← IO.ofExcept (readPacket s)
    let tag := (if i < 10 then "0" else "") ++ toString i
    unless (← IO.FS.readBinFile ("Tasks/B02-" ++ tag ++ ".json")) == s.toUTF8 do
      throw (IO.userError s!"included batch {tag} differs from disk")
    rows := rows + ws.size
    bytes := bytes + s.utf8ByteSize
    terms := terms + (ws.toList.map fun w => w.multipliers.size).sum
    claims := claims + (ws.toList.map fun w => w.claims.size).sum
  IO.println s!"{coveragePayloads.length} batches, {rows} witnesses, {terms} weights, {claims} claims, {bytes} bytes"

#eval report

-- Even valid JSON must preserve the original spelling.
#guard (readKeys "[\"0124213310\"]\r\n").toOption.isSome
#guard (readKeys "[\"0124213310\"]\n").toOption.isNone
#guard (readKeys "[\"/124213310\"]\r\n").toOption.isNone
#guard (readPacket "[]\n").toOption.isSome
#guard (readPacket "[ ]\n").toOption.isNone
#guard (readPacket "[{}]\n").toOption.isNone

theorem keys_iff {s : String} {qs : List RankOrder} :
    readKeys s = .ok qs ↔ decodeIndex s = .ok qs ∧ keyText qs = s := by
  unfold readKeys
  cases decodeIndex s with
  | error e => simp
  | ok a =>
    by_cases h : keyText a = s
    · simp [h]; grind
    · simp [h]; grind

theorem packet_iff {s : String} {ws : Array Witness} :
    readPacket s = .ok ws ↔ decodeBatch s = .ok ws ∧ packetText ws = s := by
  unfold readPacket
  cases decodeBatch s with
  | error e => simp
  | ok a =>
    by_cases h : packetText a = s
    · simp [h]; grind
    · simp [h]; grind

end Wire


deriving instance Lean.ToExpr for FivePointMonotone.Model
deriving instance Lean.ToExpr for FivePointMonotone.Claim
deriving instance Lean.ToExpr for FivePointMonotone.Witness

private def input (stx : Syntax) : Elab.Term.TermElabM String := do
  let t ← Elab.Term.elabTerm stx (some (mkConst ``String))
  match t with
  | .lit (.strVal s) => return s
  | .const n _ =>
    let some (.lit (.strVal s)) := (← getConstInfo n).value?
      | throwErrorAt stx "expected a registered string literal"
    return s
  | _ => throwErrorAt stx "expected a string literal or a named input"

elab "orderIndex% " s:term:max : term => do
  let qs ← IO.ofExcept (Wire.readKeys (← input s))
  -- Keep the term shallow even for a table with 15850 rows.
  let a := qs.toArray
  let blocks := (List.range ((a.size+127)/128)).map fun i =>
    (a.extract (128*i) (128*(i+1))).toList
  return mkApp2 (mkConst ``List.flatten [.zero]) (toTypeExpr RankOrder) (toExpr blocks)

elab "orderBatch% " s:term:max : term => do
  return toExpr (← IO.ofExcept (Wire.readPacket (← input s)))

example : orderIndex% "[]\r\n" = [] := by rfl
example : orderBatch% "[]\n" = #[] := by rfl

-- Invalid inputs must fail elaboration, never silently yield an empty table.
example : True := by
  fail_if_success have _ := orderIndex% "[1]"
  fail_if_success have _ := orderBatch% "[{}]"
  fail_if_success have _ := orderBatch% "["
  trivial

-- Keep the quoted data sequential. No acceptance result is quoted.
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
noncomputable def keys : List RankOrder := orderIndex% candidateText
noncomputable def w01 : Array Witness := orderBatch% batch01Data
noncomputable def w02 : Array Witness := orderBatch% batch02Data
noncomputable def w03 : Array Witness := orderBatch% batch03Data
noncomputable def w04 : Array Witness := orderBatch% batch04Data
noncomputable def w05 : Array Witness := orderBatch% batch05Data
noncomputable def w06 : Array Witness := orderBatch% batch06Data
noncomputable def w07 : Array Witness := orderBatch% batch07Data
noncomputable def w08 : Array Witness := orderBatch% batch08Data
noncomputable def w09 : Array Witness := orderBatch% batch09Data
noncomputable def w10 : Array Witness := orderBatch% batch10Data
noncomputable def w11 : Array Witness := orderBatch% batch11Data
noncomputable def w12 : Array Witness := orderBatch% batch12Data
noncomputable def w13 : Array Witness := orderBatch% batch13Data
noncomputable def w14 : Array Witness := orderBatch% batch14Data

noncomputable def packets : List (Array Witness) :=
  [w01, w02, w03, w04, w05, w06, w07, w08, w09, w10, w11, w12, w13, w14]

theorem firstKey : keys.head? = some #[0,1,2,4,2,1,3,3,1,0] := by rfl
theorem firstName : w01.toList.head?.map Witness.name = some "g0124333321" := by rfl
theorem firstCount : w01.size = 123 := by rfl

def FixedBatches : Prop :=
  BatchSpec w01 123 1191 ∧
  BatchSpec w02 123 518 ∧
  BatchSpec w03 123 3158 ∧
  BatchSpec w04 124 376 ∧
  BatchSpec w05 124 725 ∧
  BatchSpec w06 124 453 ∧
  BatchSpec w07 123 2387 ∧
  BatchSpec w08 124 1187 ∧
  BatchSpec w09 124 2164 ∧
  BatchSpec w10 124 1002 ∧
  BatchSpec w11 124 360 ∧
  BatchSpec w12 124 781 ∧
  BatchSpec w13 123 582 ∧
  BatchSpec w14 124 966

def Readback : Prop :=
  decodeIndex candidateText = .ok keys ∧ coveragePayloads.map decodeBatch = packets.map Except.ok

theorem fixed_iff (read : coveragePayloads.map decodeBatch = packets.map Except.ok) :
    AllBatchesAccepted ↔ FixedBatches := by
  simp only [coveragePayloads,packets,List.map_cons,List.map_nil,List.cons.injEq,and_true] at read
  obtain ⟨r01, r02, r03, r04, r05, r06, r07, r08, r09, r10, r11, r12, r13, r14⟩ := read
  constructor
  · intro h
    exact ⟨(batch_iff r01 123 1191).mp h.accepted01,
      (batch_iff r02 123 518).mp h.accepted02,
      (batch_iff r03 123 3158).mp h.accepted03,
      (batch_iff r04 124 376).mp h.accepted04,
      (batch_iff r05 124 725).mp h.accepted05,
      (batch_iff r06 124 453).mp h.accepted06,
      (batch_iff r07 123 2387).mp h.accepted07,
      (batch_iff r08 124 1187).mp h.accepted08,
      (batch_iff r09 124 2164).mp h.accepted09,
      (batch_iff r10 124 1002).mp h.accepted10,
      (batch_iff r11 124 360).mp h.accepted11,
      (batch_iff r12 124 781).mp h.accepted12,
      (batch_iff r13 123 582).mp h.accepted13,
      (batch_iff r14 124 966).mp h.accepted14⟩
  · rintro ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14⟩
    exact ⟨(batch_iff r01 123 1191).mpr h01,
      (batch_iff r02 123 518).mpr h02,
      (batch_iff r03 123 3158).mpr h03,
      (batch_iff r04 124 376).mpr h04,
      (batch_iff r05 124 725).mpr h05,
      (batch_iff r06 124 453).mpr h06,
      (batch_iff r07 123 2387).mpr h07,
      (batch_iff r08 124 1187).mpr h08,
      (batch_iff r09 124 2164).mpr h09,
      (batch_iff r10 124 1002).mpr h10,
      (batch_iff r11 124 360).mpr h11,
      (batch_iff r12 124 781).mpr h12,
      (batch_iff r13 123 582).mpr h13,
      (batch_iff r14 124 966).mpr h14⟩

/-- One common readback assumption, one common witness table, and the
unchanged index predicate, checker and coverage relation. -/
theorem transfer (h : Readback) :
    (EnumerationComplete ↔ IndexSpec keys) ∧
    (AllBatchesAccepted ↔ FixedBatches) ∧
    (CoverageComplete ↔ CoverageSpec packets) :=
  ⟨index_iff h.1,fixed_iff h.2,coverage_iff h.2⟩

def Migration : Prop := Readback →
    (EnumerationComplete ↔ IndexSpec keys) ∧
    (AllBatchesAccepted ↔ FixedBatches) ∧
    (CoverageComplete ↔ CoverageSpec packets)

def KeysLaw : Prop := ∀ {s : String} {qs : List RankOrder},
  Wire.readKeys s = .ok qs ↔ decodeIndex s = .ok qs ∧ Wire.keyText qs = s
def PacketLaw : Prop := ∀ {s : String} {ws : Array Witness},
  Wire.readPacket s = .ok ws ↔ decodeBatch s = .ok ws ∧ Wire.packetText ws = s

#audit_task Wire.keys_iff : KeysLaw
#audit_task Wire.packet_iff : PacketLaw
#audit_task transfer : Migration
#print axioms transfer
#print axioms Wire.keys_iff
#print axioms Wire.packet_iff

end OrderInput
