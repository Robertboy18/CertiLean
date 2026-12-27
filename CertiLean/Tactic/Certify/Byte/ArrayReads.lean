/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.TableCalls
public import CertiLean.Source.Claim.ByteArrayRead
public import CertiLean.Tactic.Certify.Byte.Slice

/-!
# The calls of the reads of a byte array refine under the byte array tie

* `entry`, `entries`, `callee`: the contract entry of each read of
  `Source.Model.ByteArrayOp.table` (`Contract.byteArraySizeEntry`, `Contract.scalarArraySizeEntry`,
  `Contract.byteArrayFgetEntry`, `Contract.byteArrayUgetEntry`,
  `Contract.byteArrayHashEntry`, `Contract.byteArrayValidateEntry`, `Contract.byteArrayDecEqEntry`,
  `Contract.byteArrayDecLtEntry`, `Contract.Slice.entry`),
  the list of the reads, and the external function of each read as the runtime header declares it
  (`RuntimeHeaderClight.externalFundef`).
* `byteArrayCallsRefineAt`: for definitions of the program that at the identifier of the C name of
  each read are its `callee`, at every runtime that includes the contract of each read that the
  program defines, the calls of the table refine (`TableCallsRefineAt`) at every invariant `good`
  of the world that gives the byte array tie (`PayloadTie ByteArrayHeld`), at every call relation
  within the closed calls over primitives with the table: `TableCallsRefineAt.of_runs`, with each
  source step run by its external call (`byteArraySizeExternal_callRunAt`, `ScalarArrayCall.size`,
  `byteArrayFgetExternal_callRunAt`, `ScalarArrayCall.get`, `byteArrayValidateExternal_callRunAt`,
  `byteArrayReadExternal_callRunAt` for the hash, and
  `byteArrayTestExternal_callRunAt` for the two tests of two arrays) on the values before the
  erased proof. General: every program, every caller and every such call relation.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ByteArrayCall

open Lean.Compiler.LCNF (Decl)
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Model (ByteArrayOp)

/-- The contract entry of each read of a byte array. -/
def entry : ByteArrayOp → Contract.Entry
  | .size => Contract.byteArraySizeEntry
  | .usize => Contract.scalarArraySizeEntry
  | .get => Contract.byteArrayFgetEntry
  | .uget => Contract.byteArrayUgetEntry
  | .validate => Contract.byteArrayValidateEntry
  | .hash => Contract.byteArrayHashEntry
  | .decEq => Contract.byteArrayDecEqEntry
  | .decLt => Contract.byteArrayDecLtEntry
  | .sliceEq => Contract.Slice.entry

instance entry_exact {op : ByteArrayOp} : (entry op).Exact := by
  cases op <;>
    first
    | exact .of_one fun first second => Contract.ScalarArray.Read.det first second
    | exact .of_one fun first second => Contract.ByteArrayPairRead.det first second
    | exact (inferInstance : Contract.scalarArraySizeEntry.Exact)
    | exact (inferInstance : Contract.Slice.entry.Exact)

/-- The contract entries of the reads. -/
def entries : List Contract.Entry := ByteArrayOp.all.map entry

/-- The entry of every read is one of `entries`. -/
theorem entry_mem (op : ByteArrayOp) : entry op ∈ entries :=
  List.mem_map_of_mem (ByteArrayOp.mem_all op)

/-- The external function of each read, as the runtime header declares its entry. -/
def callee (op : ByteArrayOp) : Clight.Fundef :=
  (entry op).fundef

/-- A single external read preserves the caller's invariant. The same proof
serves read-only bodies and reads between writes. -/
theorem run {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {op : ByteArrayOp} {vs s s' v} {resultTyped : CertiLean.Runtime.Value → Prop}
    (tied : ∀ {alloc state memory}, good alloc state memory →
      PayloadTie ByteArrayHeld alloc state memory)
    (included : ContractLayer.IncludesOf [entry op] runtime ghost)
    (step : op.Step vs s s' v) (typed : resultTyped v) :
    FundefCallRunAt good program runtime projectionIds (callee op) (entry op).spec.arguments
      resultTyped (presentBy op.dropped vs) s s' v := by
  cases op with
  | size =>
    obtain ⟨a, o, n, c, bytes, rfl, found, payload, small, rfl, rfl⟩ := step
    exact (byteArraySizeExternal_callRunAt tied included found payload small
      typed).fundefCallRunAt _ _
  | usize =>
    obtain ⟨a, o, n, c, bytes, rfl, found, payload, small, rfl, rfl⟩ := step
    exact (ScalarArrayCall.size .byte .word "lean_sarray_size" tied
      (ScalarArrayCall.includes_size .byte included) found payload small typed).fundefCallRunAt _ _
  | get =>
    obtain ⟨a, o, n, c, bytes, i, p, byte, rfl, found, payload, small, got, rfl, rfl⟩ := step
    exact (byteArrayFgetExternal_callRunAt tied included found payload small got
      typed).fundefCallRunAt _ _
  | uget =>
    obtain ⟨a, o, n, c, bytes, i, p, byte, rfl, found, payload, small, got, rfl, rfl⟩ := step
    exact (ScalarArrayCall.get .byte .word "lean_byte_array_uget" ScalarClight.uint8Type
      (i := i) (x := byte) tied included found payload small got typed).fundefCallRunAt _ _
  | validate =>
    obtain ⟨a, o, n, c, bytes, rfl, found, payload, rfl, rfl⟩ := step
    exact (byteArrayValidateExternal_callRunAt tied included found payload
      typed).fundefCallRunAt _ _
  | hash =>
    obtain ⟨a, o, n, c, bytes, rfl, found, payload, rfl, rfl⟩ := step
    exact (byteArrayReadExternal_callRunAt (indices := [])
      (value := .long (ToClight.stringHashBytes ⟨bytes.toArray⟩ 11))
      tied included found payload (fun _ member => absurd member List.not_mem_nil)
      (fun _ => rfl) (fun _ => ⟨.uint64 _, trivial⟩) typed).fundefCallRunAt _ _
  | sliceEq =>
    obtain ⟨_, _, _, _, rfl, left, right, rfl, rfl⟩ := step
    exact (sliceCompare tied included left right typed).fundefCallRunAt _ _
  | decEq | decLt =>
    obtain ⟨a, o, n, c, bytes, b, o', n', c', bytes', rfl, found, payload, found', payload',
      rfl, rfl⟩ := step
    exact (byteArrayTestExternal_callRunAt tied included found payload found' payload'
      typed).fundefCallRunAt _ _

/-- **The calls of the reads of a byte array refine under the byte array tie.** When the
definitions of `definitions` at the identifier of the C name of each read are its `callee`
(`defines`), at every program and every runtime that includes the contract `entry op` of each read
`op` that they define (`includes`; a read whose C function they do not define has no call to run),
the calls of `Source.Model.ByteArrayOp.table` whose C function is one of `definitions` refine at
every invariant `good` of the world that gives the
byte array tie (`tied`), at every call relation `R` within the closed calls over primitives `q`
with the table (`closed`), where `q` has no call of a name of the table that `primitives` has none
of (`lift`; at `q := primitives` it is `fun _ _ _ _ _ => id`): `TableCallsRefineAt.of_runs`, each
step run by its external call on the array and, for `ByteArray.get`, the index before the erased
proof. -/
theorem byteArrayCallsRefineAt {program : CheckedProgram}
    {definitions : List (Clight.Ident × Clight.GlobDef)} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (tied : ∀ {allocation state memory}, good allocation state memory →
      PayloadTie ByteArrayHeld allocation state memory)
    (includes :
      ∀ (op : ByteArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ definitions →
            ContractLayer.IncludesOf [entry op] runtime ghost)
    (defines :
      ∀ (op : ByteArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ definitions → fundef = callee op)
    {directContext : Direct.Context} {caller : Clight.Function} {P : List (Decl .impure)}
    {primitives q : CertiLean.Runtime.Primitives}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (lift :
      ∀ op values state finalState result,
        ¬ primitives.call (ByteArrayOp.name op) values state finalState result →
          ¬ q.call (ByteArrayOp.name op) values state finalState result)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (q.withTable ByteArrayOp.table).call Source.Model.enter Source.Model.leave
          name arguments state finalState result) :
    TableCallsRefineAt ByteArrayOp.table good program runtime projectionIds P primitives
      directContext caller R (definitions := definitions) :=
  TableCallsRefineAt.of_runs callee (fun op => (entry op).spec.arguments)
    (fun _ => ⟨_, _, rfl⟩) (fun _ _ _ _ _ step => ByteArrayOp.Step.reads step) lift defines
    closed fun op _ _ identifier_eq member => fun step typed =>
      run tied (includes op _ _ identifier_eq member) step typed

end CertiLean.Tactic.Certify.ByteArrayCall
