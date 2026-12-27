/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Certify.StringCall
public import CertiLean.Contract.Exact.String
public import CertiLean.Contract.NameEq
public import CertiLean.Contract.StepsTo
public import CertiLean.Contract.String.Hash
public import CertiLean.Simulation.Concrete.Data.ReleaseFields
public import CertiLean.Simulation.Concrete.Data.ScalarProjLet
public import CertiLean.Source.Claim.NameCall
public import CertiLean.Tactic.Certify.Table.Closing

/-!
# The names of the source heap in memory, and the calls of the functions on them

* `StringAt.holds`: under the string tie, the word of a string of the heap is a string object.
* `NameNode.holds`: the word of the object of one part of a name points to a constructor object of 32
  bytes with the words of its two fields and its hash word.
* `NameAt.holds`: the word of a name of the heap is that name in memory (`Contract.NameHolds`), with
  the same function for the hash words. It asks for the scalar areas of the constructor objects
  (`ScalarHeapReady`), the string tie and the big numbers of the ghost.
* `NameCall.Held`: what the calls of an operation of the table `NameOp` read of the memory. Both
  functions read strings; the comparison also reads the hash words of the names, which are scalar
  fields, and their numbers.
* `NameCall.refines`: **the rule of the contract refines every step of the operation**, at every
  invariant that gives what its calls read. The calls change no memory.
* `NameCall.callsRefineAt`: so the calls of the table refine at such an invariant, in every program
  whose definitions of the two functions are the external functions of the contracts (`Externals`).

All results hold for every related world, source state and memory, every name, every function for the
hash words and every reading of the strings (`ObjectReading`).
-/

@[expose] public section

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Tactic.Certify.StringCall (StringTie)

namespace CertiLean.Source.Model

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
  {ghost : MpzGhost} {word : Concrete.Value}

/-- Under the string tie, the word of a string of the heap is a string object. -/
theorem StringAt.holds [ObjectReading] {text : String} {value : CertiLean.Runtime.Value}
    (at_ : StringAt state text value) (strings : StringTie allocation state memory)
    (related : allocation.ValueRelation value word) :
    Claim.stringObjectRep.holds memory text word := by
  obtain ⟨address, object, _, _, _, rfl, found, payload⟩ := at_
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
  obtain ⟨text', bytes, holds⟩ := strings _ _ _ _ _ _ found payload
  obtain rfl := CertiLean.Runtime.stringRuntimeBytes_inj.mp bytes
  exact ObjectReading.object holds

/-- The word of the object of one part of a name points to a constructor object of 32 bytes: its
header word is at byte 4, the words of its prefix and of its component are at 8 and 16, and its hash
word is at 24. -/
theorem NameNode.holds {tag : Nat} {hash : UInt64} {pre component value : CertiLean.Runtime.Value}
    (node : NameNode state tag hash pre component value)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (scalars : ScalarHeapReady allocation state memory)
    (related : allocation.ValueRelation value word) :
    ∃ block preWord componentWord, word = .pointer block Offset.zero ∧
      memory.load .int32 block 4 = some (.int (packedConstructorHeader tag 2 32)) ∧
      memory.load .int64 block 8 = some preWord ∧ allocation.ValueRelation pre preWord ∧
      memory.load .int64 block 16 = some componentWord ∧
      allocation.ValueRelation component componentWord ∧
      memory.load .int64 block 24 = some (.long hash) := by
  obtain ⟨address, object, bytes, rfl, found, rfl, payload, stored⟩ := node
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
  have fields := relation.constructors _ _ _ _ _ found payload
  obtain ⟨preWord, preRelated, preLoad⟩ :=
    relation.objectFieldLoad found payload (index := 0) rfl
  obtain ⟨componentWord, componentRelated, componentLoad⟩ :=
    relation.objectFieldLoad found payload (index := 1) rfl
  have valid := relation.sourceWellFormed.validObjects _ _ found
  rw [CertiLean.Runtime.HeapObject.Valid, payload] at valid
  have header := fields.headerRead.headerWordRead
  have length : bytes.length = 8 := by cases stored; rfl
  rw [valid.2.2.1, length] at header
  change _ = some (Concrete.Value.int (packedConstructorHeader _ 2 (constructorBlockBytes 2 0 8)))
    at header
  rw [show constructorBlockBytes 2 0 8 = 32 by decide] at header
  exact ⟨_, preWord, componentWord, rfl, header, preLoad,
    ⟨preRelated, fields.objectFieldsAllocated 0 _ rfl⟩, componentLoad,
    ⟨componentRelated, fields.objectFieldsAllocated 1 _ rfl⟩,
    scalars.scalarProjectionLoad (blocks := allocation.embedding.toBlock) (fieldType := .uint64)
      (.constructor (wordIndex := 2) (offset := 0) found payload rfl rfl stored
        (Nat.le_of_eq (Nat.zero_add _)) (by rw [List.drop_zero, List.take_length]))
      rfl (.uint64 hash) rfl⟩

/-- **The word of a name of the heap is that name in memory**, with the same function `hashOf` for the
hash words. -/
theorem NameAt.holds [ObjectReading] {hashOf : Name → UInt64}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (scalars : ScalarHeapReady allocation state memory)
    (strings : StringTie allocation state memory)
    (numbers : ghost.Ties allocation state.heap memory) {name : Name}
    {value : CertiLean.Runtime.Value} (at_ : NameAt hashOf state name value)
    (related : allocation.ValueRelation value word) :
    Contract.NameHolds hashOf ghost memory name word := by
  induction name generalizing value word with
  | anonymous =>
    cases at_
    cases related.representation
    rfl
  | str p text ih =>
    obtain ⟨_, _, node, rest, string⟩ := at_
    obtain ⟨block, preWord, componentWord, rfl, header, first, firstRelated, second, secondRelated,
      hash⟩ := node.holds relation scalars related
    exact ⟨block, preWord, componentWord, rfl, header, first, ih rest firstRelated, second,
      string.holds strings secondRelated, hash⟩
  | num p n ih =>
    obtain ⟨_, _, node, rest, number⟩ := at_
    obtain ⟨block, preWord, componentWord, rfl, header, first, firstRelated, second, secondRelated,
      hash⟩ := node.holds relation scalars related
    exact ⟨block, preWord, componentWord, rfl, header, first, ih rest firstRelated, second,
      MpzGhost.natOf_of_natRep numbers number secondRelated, hash⟩

end CertiLean.Source.Model

namespace CertiLean.Tactic.Certify.NameCall

open CertiLean.EmitC.Simulation
open CertiLean.Source.Model (NameOp)

/-- The contract of each function. -/
def entry : NameOp → Contract.Entry
  | .beq => Contract.nameEqEntry
  | .hash => Contract.stringHashEntry

instance entry_exact {op : NameOp} : (entry op).Exact := by
  cases op with
  | beq => exact (inferInstance : Contract.nameEqEntry.Exact)
  | hash => exact (inferInstance : Contract.stringHashEntry.Exact)

/-- The contracts of the table. -/
def entries : List Contract.Entry := NameOp.all.map entry

/-- The contract of each function is in the list. -/
theorem entry_mem (op : NameOp) : entry op ∈ entries :=
  List.mem_map_of_mem (NameOp.mem_all op)

/-- The C declaration of a function, from the signature of its contract. -/
def callee (op : NameOp) : Clight.Fundef :=
  (entry op).fundef

/-- Every function of the table that the program defines is the external function of its contract. -/
def Externals (program : CheckedProgram) : Prop :=
  ∀ op : NameOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

/-- **What the calls of an operation read of the memory**: the strings (`StringTie`), and for the
comparison of two names also the scalar areas of the constructor objects (`ScalarHeapReady`), which
hold the hash words, and the big numbers of the ghost. -/
def Held [ObjectReading] (ghost : MpzGhost) (op : NameOp) (allocation : BlockAllocation)
    (state : CertiLean.Runtime.State) (memory : Memory.State) : Prop :=
  StringTie allocation state memory ∧ (op = .beq →
    ScalarHeapReady allocation state memory ∧ ghost.Ties allocation state.heap memory)

/-- The C word of the comparison of two names. -/
private theorem word_beq (name name' : Name) :
    (if name = name' then (1 : UInt32) else 0) = (name.beq name').toUInt8.toUInt32 := by
  by_cases same : name = name'
  · rw [ite_eq_left same, show name.beq name' = true from Name.beq_iff_eq.mpr same]
    rfl
  · rw [ite_eq_right same, show name.beq name' = false from
      Bool.eq_false_iff.mpr fun equal => same (Name.beq_iff_eq.mp equal)]
    rfl

variable {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- **The rule of the contract refines every step of the operation**, at every invariant `good` that
gives what its calls read (`held`): the call returns the word of the result and changes neither the
memory nor the world. -/
theorem refines [ObjectReading] {op : NameOp} {arguments : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (held : ∀ {allocation memory}, good allocation state memory →
      Held ghost op allocation state memory)
    (step : op.Step arguments state later result) :
    RuleRefines good ids ((entry op).rule ghost) arguments state later result := by
  intro _ allocation memory _ relation tied _ related
  obtain rfl := step.state_eq
  obtain ⟨strings, words⟩ := held tied
  cases op with
  | beq =>
    obtain ⟨_, name, name', _, _, rfl, first, second, -, rfl⟩ := step
    obtain ⟨scalars, numbers⟩ := words rfl
    rcases related with _ | ⟨related, _ | ⟨related', _ | _⟩⟩
    exact ⟨_, allocation, memory,
      Contract.NameEq.of_holds (first.holds relation scalars strings numbers related)
        (second.holds relation scalars strings numbers related'),
      .refl relation tied, word_beq name name' ▸ ⟨.uint8 _, trivial⟩⟩
  | hash =>
    obtain ⟨text, _, rfl, string, -, rfl⟩ := step
    rcases related with _ | ⟨related, _ | _⟩
    exact ⟨_, allocation, memory, ⟨_, text, rfl, string.holds strings related, rfl, rfl⟩,
      .refl relation tied, ⟨.uint64 _, trivial⟩⟩

/-- **The calls of the table refine at every invariant `good`** that gives what the calls of the
operations of `unit` read (`held`), in every program and every runtime with the contracts
(`available`), for the calls of the C functions of a `unit` with distinct definition names whose
definitions of the two functions are the external functions of the contracts (`externals`). -/
theorem callsRefineAt [reading : ObjectReading] {unit program : CheckedProgram}
    {runtime : Runtime.Interface} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {directContext : Direct.Context} {caller : Clight.Function}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (nodup : (unit.input.definitions.map Prod.fst).Nodup) (externals : Externals unit)
    (available : ContractLayer.IncludesOf entries runtime ghost)
    (held :
      ∀ (op : NameOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ unit.input.definitions →
            ∀ {allocation state memory}, good allocation state memory →
              Held ghost op allocation state memory)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable NameOp.table).call Source.Model.enter Source.Model.leave name
          arguments state finalState result) :
    TableCallsRefineAt NameOp.table good program runtime ids P primitives directContext caller R
      (definitions := unit.input.definitions) := by
  refine TableCallsRefineAt.of_runs (q := primitives) callee (fun op => (entry op).spec.arguments)
    (fun _ => ⟨_, _, rfl⟩) (fun _ _ _ _ _ step => NameOp.Step.reads step) (fun _ _ _ _ _ => id)
    (EndToEnd.tableDefines .names callee nodup externals) closed ?_
  intro op identifier fundef named member _ _ _ _ _ step typed
  rw [presentBy_eq_self (dropped := NameOp.table.dropped op) (by cases op <;> decide)]
  exact ((refines (held op _ _ named member) step).externalCallRunAt available (entry_mem op)
    typed).fundefCallRunAt _ _

end CertiLean.Tactic.Certify.NameCall
