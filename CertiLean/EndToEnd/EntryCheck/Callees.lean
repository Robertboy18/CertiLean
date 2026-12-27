/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Body.Uniform
public import CertiLean.EndToEnd.Closing.Module

/-!
# The Boolean check that the members of a module are ready callees at every runtime interface

The module route (`EndToEnd/Closing/Module.lean`, `EntryCheck.Calls.returns_of_moduleReadback`)
asks every member of a module to be a `ReadyCallee` at every runtime interface. This file decides
that premise by one Boolean check, which validates each body at one fixed runtime interface:

* `Closing.Input.atIndex input index index_lt` is the input of the function at `index` of the
  evaluation of `input`, and `Closing.Input.membersAt input indices` the inputs at the indices
  `indices` (those in range), the members of a module of one evaluation. They have the complete
  program certificate and the program of `input`, by definition.
* `Closing.moduleFunctions_of_mem`: when the declaration names of the members are distinct, the
  function map `Closing.moduleFunctions members` maps the name of every member to its function,
  and so does the map `Closing.moduleLinkedFunctions members links` of the module linked with
  `links` (`Closing.moduleLinkedFunctions_of_mem`).
* `EntryCheck.Calls.moduleLinks names`: the links of the header-row externs among `names` (the
  `lean.h` functions of `UIntHeaderClight.definitions`), each name with the function of its table
  body over the naming `LP64ClightContext.sourceIdentifier` of the lowering; each is an
  `ExternLink` (`EntryCheck.Calls.moduleLinks_linked`), the premise `linked` of
  `Closing.moduleCallRefines_linked_at`.
* `EntryCheck.Calls.readyCheck input members targets member witness`: the line-route test of
  the member (`Closing.Input.lineCalleeCheck`) and the body validator on its body with the witness
  `witness`, over the call table of `targets` at any function map, under
  `BodyProfile.everyRuntime` at the runtime interface `Runtime.Interface.empty` and the projection
  identifiers `dispatcherIds`.
* `EntryCheck.Calls.readyCallee_of_readyCheck`: a member that passes `readyCheck` is a
  `ReadyCallee` of the module at the function map of the call table at every runtime interface and
  projection identifiers: the validator under `BodyProfile.everyRuntime` takes the same value at
  all of them (`BodyModule.validate_everyRuntime`), so `BodyModule.validate_sound` certifies the
  body there.
* `EntryCheck.Calls.calleesCheck input entries targets`: the header test of `input`, the
  distinct names of the members `input.membersAt (entries.map Prod.fst)` and `readyCheck` at each
  entry `(index, witness)`; `EntryCheck.Calls.callees_of_calleesCheck` is its soundness, at a
  function map that maps the name of every member to its function: the premise `callees` of
  `returns_of_moduleReadback` at every runtime interface and projection identifiers.

The check is a kernel computation: it runs the line-route test and the body validator, and
builds no runtime interface beyond `Runtime.Interface.empty`.

Scope: `BodyProfile.everyRuntime` holds the header facts of the LP64 Clight1 header
`Config.lp64Facts.header`, so the check accepts the inputs with that header: `inlineClosure` and
`filtered` are `false` (the inputs of `Closing.Input.ofChecks` at `inlineClosure = false`). The
inline-closure header and the filtered headers (`Program.HeaderBoundary.withoutDefined`) have no
profile of every runtime interface yet.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace Closing

namespace Input

/-- The input of the function at `index` of the evaluation of `input`: `input` with the position
`index`. It has the complete program certificate and the program of `input`. -/
def atIndex (input : Input) (index : Nat) (index_lt : index < input.evaluation.definitions.length) :
    Input :=
  { input with index, index_lt }

/-- The inputs of the functions at the indices `indices` of the evaluation of `input`, in their
order, skipping the indices out of range: the members of a module of one evaluation. -/
def membersAt (input : Input) (indices : List Nat) : List Input :=
  indices.filterMap fun index =>
    if index_lt : index < input.evaluation.definitions.length then
      some (input.atIndex index index_lt)
    else none

/-- Every member of `input.membersAt indices` is the input at one of the indices. -/
theorem mem_membersAt {input : Input} {indices : List Nat} {member : Input}
    (mem : member ∈ input.membersAt indices) :
    ∃ index ∈ indices, ∃ index_lt, member = input.atIndex index index_lt := by
  obtain ⟨index, mem, found⟩ := List.mem_filterMap.mp mem
  split at found
  · next index_lt => exact ⟨index, mem, index_lt, (Option.some.inj found).symm⟩
  · cases found

/-- An input is a member of the inputs of its evaluation at indices that contain its own. -/
theorem self_mem_membersAt {input : Input} {indices : List Nat} (mem : input.index ∈ indices) :
    input ∈ input.membersAt indices :=
  List.mem_filterMap.mpr ⟨input.index, mem, by rw [dite_eq_left input.index_lt]; rfl⟩

end Input

/-- When the declaration names of the members are distinct, `moduleFunctions members` maps the
name of every member to its Clight function. -/
theorem moduleFunctions_of_mem {members : List Input} {member : Input}
    (nodup : (members.map (·.declaration.name)).Nodup) (mem : member ∈ members) :
    moduleFunctions members member.declaration.name = some member.function := by
  induction members with
  | nil => cases mem
  | cons head tail ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    unfold moduleFunctions at ih ⊢
    rw [EmitC.Utf8.Name.bytesBEq_eq] at ih ⊢
    rw [List.find?_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · simp only [beq_self_eq_true, Option.map_some]
    · have ne : (head.declaration.name == member.declaration.name) = false := by
        rw [beq_eq_false_iff_ne]
        intro same
        exact nodup.1 (same ▸ List.mem_map_of_mem mem)
      rw [ne]
      exact ih nodup.2 mem

/-- When the declaration names of the members are distinct, the map
`moduleLinkedFunctions members links` of the module linked with `links` maps the name of every
member to its Clight function, for every list of links: the members come first. -/
theorem moduleLinkedFunctions_of_mem {members : List Input} {member : Input}
    (links : List (Name × Clight.Function)) (nodup : (members.map (·.declaration.name)).Nodup)
    (mem : member ∈ members) :
    moduleLinkedFunctions members links member.declaration.name = some member.function := by
  rw [moduleLinkedFunctions, moduleFunctions_of_mem nodup mem]
  rfl

end Closing

namespace EntryCheck.Calls

/-- The module of the inputs `members`: their declarations. -/
abbrev moduleDecls (members : List Closing.Input) : List (Decl .impure) :=
  members.map Closing.Input.declaration

/-- The links of the header-row externs among `names`: each name that has a table body
(`Header.rowBodyOf?`, the `lean.h` functions of `UIntHeaderClight.definitions`) with the function
of that body over the naming `LP64ClightContext.sourceIdentifier` of the lowering
(`Header.headerFunctions`), in the order of `names`; the other names are skipped. -/
def moduleLinks (names : List Name) : List (Name × Clight.Function) :=
  names.filterMap fun name =>
    (Header.headerFunctions LP64ClightContext.sourceIdentifier name).map (name, ·)

/-- Every link of `moduleLinks names` is an `ExternLink`: the function of the table body of its
name over the injective naming `LP64ClightContext.sourceIdentifier`
(`Header.HeaderLink.of_headerFunctions`). -/
theorem moduleLinks_linked (names : List Name) :
    ∀ link ∈ moduleLinks names, Header.ExternLink link.1 link.2 := by
  intro link mem
  obtain ⟨name, -, found⟩ := List.mem_filterMap.mp mem
  obtain ⟨function, functionFound, rfl⟩ := Option.map_eq_some_iff.mp found
  exact .inl (Header.HeaderLink.of_headerFunctions LP64ClightContext.sourceIdentifier_injective
    functionFound)

/-- The check of one member `member` of the module of `members` with the witness `witness`: the
line-route test `Closing.Input.lineCalleeCheck`, and `BodyModule.validate` of its body over its
generated callee (`Closing.Input.LineCalleeReady.callee`) and the call table of `targets` at the
function map `functions`, under `BodyProfile.everyRuntime` at the runtime interface
`Runtime.Interface.empty` and the projection identifiers `dispatcherIds`, with the arities of the
declarations of the module. -/
noncomputable def readyCheck (input : Closing.Input) (members : List Closing.Input)
    {functions : Name → Option Clight.Function}
    (targets : List (CallTarget input.program functions))
    (member : Closing.Input) (witness : BodyWitness) : Bool :=
  if ready : member.lineCalleeCheck = true then
    BodyModule.validate
      (BodyProfile.everyRuntime input.program .empty dispatcherIds
        (GlobalInfo.ofDecls (moduleDecls members)))
      { targets } (moduleDecls members)
      ((Closing.Input.of_lineCalleeCheck member ready).callee input.program .empty) witness
      member.code
  else false

/-- **`readyCheck` is sound at every runtime interface.** Let the input `input` have the header
of `Config.lp64Facts`, the header of the profile `BodyProfile.everyRuntime` (`input.inlineClosure`
and `input.filtered` are `false`). A member of its evaluation that passes `readyCheck`, and whose
name the function map `functions` of the call table maps to its function, is a `ReadyCallee` of
the module of `members` at `functions`, at every runtime interface `runtime` and projection
identifiers `projectionIds`:
`BodyModule.validate_everyRuntime` moves the validation from `Runtime.Interface.empty` and
`dispatcherIds` to them, and `BodyModule.validate_sound` with
`Closing.Input.LineCalleeReady.readyCallee` gives the `ReadyCallee`. -/
theorem readyCallee_of_readyCheck {input : Closing.Input} {members : List Closing.Input}
    {functions : Name → Option Clight.Function}
    {targets : List (CallTarget input.program functions)}
    (inlineClosure : input.inlineClosure = false) (filtered : input.filtered = false)
    {index : Nat} {index_lt : index < input.evaluation.definitions.length} {witness : BodyWitness}
    (checked : readyCheck input members targets (input.atIndex index index_lt) witness = true)
    (lookup :
      functions (input.atIndex index index_lt).declaration.name =
        some (input.atIndex index index_lt).function)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers) :
    Nonempty (ReadyCallee input.programCertificate input.program runtime projectionIds
      (moduleDecls members)
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (moduleDecls members)))
      functions (input.atIndex index index_lt).declaration) := by
  unfold readyCheck at checked
  split at checked
  · next ready =>
    have valid :
        BodyModule.validate
          (BodyProfile.everyRuntime input.program runtime projectionIds
            (GlobalInfo.ofDecls (moduleDecls members)))
          { targets } (moduleDecls members)
          ((Closing.Input.of_lineCalleeCheck _ ready).callee input.program runtime) witness
          (input.atIndex index index_lt).code = true :=
      (BodyModule.validate_everyRuntime { targets } (moduleDecls members)
        (GlobalInfo.ofDecls (moduleDecls members)) projectionIds dispatcherIds
        (callee₁ := (Closing.Input.of_lineCalleeCheck _ ready).callee input.program runtime)
        (callee₂ := (Closing.Input.of_lineCalleeCheck _ ready).callee input.program .empty)
        rfl rfl witness _).trans checked
    refine ⟨(Closing.Input.of_lineCalleeCheck _ ready).readyCallee lookup ?_⟩
    rcases input with ⟨_, _, _ | _, _, _, _ | _, _, _, _, _, _⟩ <;>
      first
        | exact BodyModule.validate_sound valid
        | exact Bool.noConfusion inlineClosure
        | exact Bool.noConfusion filtered
  · cases checked

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/-- **The Boolean check of the callees of a module.** The members of the module are the inputs
`input.membersAt (entries.map Prod.fst)` of the evaluation of `input` at the indices of the
entries `entries`, over the call table of `targets` at any function map: the header of `input` is
the header of `Config.lp64Facts` (`input.inlineClosure` and `input.filtered` are `false`), the
declaration names of the members are distinct, and each entry `(index, witness)` has an index in
range whose input passes `readyCheck` with the witness `witness`. The names are compared by the
UTF-8 bytes of their components (`EmitC.Utf8.Name.bytesDecEq`). -/
noncomputable def calleesCheck (input : Closing.Input) (entries : List (Nat × BodyWitness))
    {functions : Name → Option Clight.Function}
    (targets : List (CallTarget input.program functions)) : Bool :=
  !input.inlineClosure && !input.filtered &&
    decide (((input.membersAt (entries.map Prod.fst)).map (·.declaration.name)).Nodup) &&
    entries.all fun entry =>
      if index_lt : entry.1 < input.evaluation.definitions.length then
        readyCheck input (input.membersAt (entries.map Prod.fst)) targets
          (input.atIndex entry.1 index_lt) entry.2
      else false

end ByteComparisons

/-- The declaration names of the members of a module that passes `calleesCheck` are distinct. -/
theorem nodup_of_calleesCheck {input : Closing.Input} {entries : List (Nat × BodyWitness)}
    {functions : Name → Option Clight.Function}
    {targets : List (CallTarget input.program functions)}
    (checked : calleesCheck input entries targets = true) :
    ((input.membersAt (entries.map Prod.fst)).map (·.declaration.name)).Nodup := by
  simp only [calleesCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact checked.1.2

/-- **`calleesCheck` is sound at every runtime interface.** When `calleesCheck` holds over a call
table at the function map `functions`, and `functions` maps the name of every member to its
function (`lookups`; `Closing.moduleFunctions_of_mem` and `Closing.moduleLinkedFunctions_of_mem`
give it at the maps of the module, from `nodup_of_calleesCheck`), every member of the module is a
`ReadyCallee` of the module `moduleDecls members` at `functions` (where `members` is
`input.membersAt (entries.map Prod.fst)`), at every runtime interface and projection
identifiers: the premise `callees` of `returns_of_moduleReadback`. -/
theorem callees_of_calleesCheck {input : Closing.Input} {entries : List (Nat × BodyWitness)}
    {functions : Name → Option Clight.Function}
    {targets : List (CallTarget input.program functions)}
    (checked : calleesCheck input entries targets = true)
    (lookups :
      ∀ member ∈ input.membersAt (entries.map Prod.fst),
        functions member.declaration.name = some member.function)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers) :
    ∀ member ∈ input.membersAt (entries.map Prod.fst),
      Nonempty (ReadyCallee input.programCertificate input.program runtime projectionIds
        (moduleDecls (input.membersAt (entries.map Prod.fst)))
        (Source.Model.prims.withPartialApply
          (GlobalInfo.ofDecls (moduleDecls (input.membersAt (entries.map Prod.fst)))))
        functions member.declaration) := by
  intro member mem
  have lookup := lookups member mem
  simp only [calleesCheck, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at checked
  obtain ⟨⟨⟨inlineClosure, filtered⟩, _⟩, entries_checked⟩ := checked
  obtain ⟨index, index_mem, index_lt, rfl⟩ := Closing.Input.mem_membersAt mem
  obtain ⟨entry, entry_mem, rfl⟩ := List.mem_map.mp index_mem
  have entryChecked := entries_checked entry entry_mem
  rw [dite_eq_left index_lt] at entryChecked
  exact readyCallee_of_readyCheck inlineClosure filtered entryChecked lookup runtime projectionIds

end EntryCheck.Calls

end CertiLean.EndToEnd
