/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.EntryCheck
import CertiLean.EndToEnd.Body.Profile
import CertiLeanTest.Certify.Calls

/-!
# The module route of `EntryCheck.Calls.returns_of_moduleReadback` at `nextTwice`

`nextTwice` calls `next` twice (`CertiLeanTest.Certify.Calls`). Its inputs and that of `next`,
in the evaluation of `nextTwice`, are the members of one module (`nextTwiceMembers`). Here:

* `nextTwice_lineReady` and `next_lineReady`: both inputs are of the line route
  (`Closing.Input.LineCalleeReady`), from the kernel's reduction of `Closing.Input.lineCalleeCheck`.
* `nextTwice_moduleBodyReady` and `next_moduleBodyReady`: `body_ready` certifies both bodies over
  their generated callees at a runtime interface variable under `BodyProfile.everyRuntime`, which
  has no fact of a layer of the runtime (the call target of `next` for `nextTwice`; the `switch`
  of `next` on its literals).
* `nextTwice_moduleCallees`: both members are `ReadyCallee`s of the module at every runtime
  interface (`Closing.Input.LineCalleeReady.readyCallee`): the premise `callees`.
* `nextTwice_moduleReadback`: the readback equation at the fuel 4 for every shade (one kernel
  evaluation each).
* `nextTwice_moduleReturns`: `Returns` of the call of `nextTwice`'s function on every shade at
  every runtime interface (`returns_of_moduleReadback`), from the module route, beside the
  `total` that certify states on the call route.
* `nextTwice_moduleRuns`: the entry run `RunsToFinal` of the program with the entry
  `certilean_entry` at every runtime interface, with the shade's index as the word
  (`runs_of_moduleReadback`).
* `nextTwice_calleesCheck`: the Boolean check `calleesCheck` holds at the entries
  `nextTwiceEntries` (the indices 1 of `nextTwice` and 0 of `next` in the evaluation, with the
  witnesses that `body_ready?` finds) and the call target `next` (`nextTwiceTargets`), by one
  kernel evaluation. Its members are `nextTwiceMembers` (`nextTwice_membersAt`).
* `nextTwice_calleesReturns` and `nextTwice_calleesRuns`: `Returns` and the entry run of
  `nextTwice` at every runtime interface from `calleesCheck` (`returns_of_calleesCheck`,
  `runs_of_calleesCheck`), with no premise about a runtime interface.
-/

namespace CertiLeanTest.EndToEnd.EntryCheck.ModuleReturns

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open CertiLeanTest.Certify.Calls

/-- The inputs of `nextTwice` and of `next`, which it calls, in the evaluation of `nextTwice`. -/
noncomputable abbrev nextTwiceMembers : List Closing.Input :=
  [nextTwice.certified.input, nextTwice.certified.callee.CertiLeanTest.Certify.Calls.next.input]

/-- The input of `nextTwice` is of the line route: `Closing.Input.lineCalleeCheck` reduces to
`true`. -/
theorem nextTwice_lineReady : nextTwice.certified.input.LineCalleeReady :=
  Closing.Input.of_lineCalleeCheck _ (by decide +kernel)

/-- The input of `next` in the evaluation of `nextTwice` is of the line route:
`Closing.Input.lineCalleeCheck` reduces to `true`. -/
theorem next_lineReady :
    nextTwice.certified.callee.CertiLeanTest.Certify.Calls.next.input.LineCalleeReady :=
  Closing.Input.of_lineCalleeCheck _ (by decide +kernel)

/-- The body of `nextTwice` is certified over its generated callee in the module of
`nextTwiceMembers` at every runtime interface: the call target `next`, under
`BodyProfile.everyRuntime`. -/
theorem nextTwice_moduleBodyReady {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} :
    CalleeBodyReady nextTwice.certified.input.programCertificate nextTwice.certified.input.program
      runtime projectionIds (EntryCheck.Calls.moduleDecls nextTwiceMembers)
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls (EntryCheck.Calls.moduleDecls nextTwiceMembers)))
      (Closing.moduleFunctions nextTwiceMembers)
      (nextTwice_lineReady.callee nextTwice.certified.input.program runtime)
      nextTwice.certified.input.code := by
  body_ready (BodyProfile.everyRuntime _ runtime projectionIds
      (GlobalInfo.ofDecls (EntryCheck.Calls.moduleDecls nextTwiceMembers))) using
    { targets :=
        [CallTarget.mk `CertiLeanTest.Certify.Calls.next
          nextTwice.certified.callee.CertiLeanTest.Certify.Calls.next.input.identifier
          nextTwice.certified.callee.CertiLeanTest.Certify.Calls.next.input.function
          (by decide +kernel)
          (nextTwice.certified.callee.CertiLeanTest.Certify.Calls.next.input.function_mem
            (by decide +kernel))
          (Program.Certificate.definitionNamesNodup
            nextTwice.certified.input.programCertificate)] }

/-- The body of `next` is certified over its generated callee in the module of
`nextTwiceMembers` at every runtime interface, under `BodyProfile.everyRuntime`. -/
theorem next_moduleBodyReady {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} :
    CalleeBodyReady
      nextTwice.certified.callee.CertiLeanTest.Certify.Calls.next.input.programCertificate
      nextTwice.certified.callee.CertiLeanTest.Certify.Calls.next.input.program
      runtime projectionIds (EntryCheck.Calls.moduleDecls nextTwiceMembers)
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls (EntryCheck.Calls.moduleDecls nextTwiceMembers)))
      (Closing.moduleFunctions nextTwiceMembers)
      (next_lineReady.callee
        nextTwice.certified.callee.CertiLeanTest.Certify.Calls.next.input.program runtime)
      nextTwice.certified.callee.CertiLeanTest.Certify.Calls.next.input.code := by
  body_ready (BodyProfile.everyRuntime _ runtime projectionIds
      (GlobalInfo.ofDecls (EntryCheck.Calls.moduleDecls nextTwiceMembers)))

/-- Every member of `nextTwiceMembers` is a `ReadyCallee` of their module at every runtime
interface: the premise `callees` of `returns_of_moduleReadback`. -/
theorem nextTwice_moduleCallees (runtime : Concrete.Runtime.Interface) :
    ∀ member ∈ nextTwiceMembers,
      Nonempty (ReadyCallee nextTwice.certified.input.programCertificate
        nextTwice.certified.input.program runtime dispatcherIds
        (EntryCheck.Calls.moduleDecls nextTwiceMembers)
        (Source.Model.prims.withPartialApply
          (GlobalInfo.ofDecls (EntryCheck.Calls.moduleDecls nextTwiceMembers)))
        (Closing.moduleFunctions nextTwiceMembers) member.declaration) := by
  intro member mem
  simp only [nextTwiceMembers, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨nextTwice_lineReady.readyCallee (by decide +kernel) nextTwice_moduleBodyReady⟩
  · exact ⟨next_lineReady.readyCallee (by decide +kernel) next_moduleBodyReady⟩

/-- The readback of `nextTwice` in the module of `nextTwiceMembers` answers the call on every
shade with the shade `nextTwice s` at the fuel 4. -/
theorem nextTwice_moduleReadback (s : Shade) :
    EntryCheck.Calls.ModuleReadback nextTwiceMembers nextTwice.certified.input 4
      [.uint8 s.ctorIdx.toUInt8] (.uint8 (nextTwice s).ctorIdx.toUInt8) := by
  cases s <;> (unfold EntryCheck.Calls.ModuleReadback; validate_rfl)

/-- **`nextTwice` returns at every runtime interface.** The call of `nextTwice`'s function on the
Clight value of every shade returns the Clight value of `nextTwice s`
(`returns_of_moduleReadback` with no link). -/
theorem nextTwice_moduleReturns (s : Shade) :
    Returns nextTwice.certified.input.program nextTwice.certified.input.function
      [.uint8 s.ctorIdx.toUInt8] (.uint8 (nextTwice s).ctorIdx.toUInt8) :=
  EntryCheck.Calls.returns_of_moduleReadback (members := nextTwiceMembers)
    (projectionIds := dispatcherIds) (links := [])
    (fun _ link => by cases link)
    (by rw [Closing.moduleLinkedFunctions_nil]; exact nextTwice_moduleCallees) (by decide +kernel)
    (List.mem_cons_self ..) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (EntryCheck.of_typedCheck (by cases s <;> decide +kernel)) (nextTwice_moduleReadback s)

attribute [local instance high] CertiLean.CompCert.V318.Clight.decEqCType

/-- **The entry run of `nextTwice` at every runtime interface.** Every checked program whose input
is that of `nextTwice` with the entry `certilean_entry` that calls `nextTwice`'s function on
the shade `s` runs at every runtime interface from every initial state to a final state with the
index of `nextTwice s` as its result (`runs_of_moduleReadback` with no link). -/
theorem nextTwice_moduleRuns (s : Shade) (temp : Clight.Ident) :
    ∀ program : CheckedProgram,
      program.input = EntryPointClight.zeroParameterProgram
        nextTwice.certified.input.program.input
        (LP64ClightContext.sourceIdentifier "certilean_entry")
        (EntryPointClight.callEntry nextTwice.certified.input.identifier temp
          nextTwice.certified.input.function [.uint8 s.ctorIdx.toUInt8]) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state (nextTwice s).ctorIdx.toUInt8.toUInt32 :=
  EntryCheck.Calls.runs_of_moduleReadback (members := nextTwiceMembers)
    (projectionIds := dispatcherIds) (links := [])
    (fun _ link => by cases link)
    (by rw [Closing.moduleLinkedFunctions_nil]; exact nextTwice_moduleCallees) (by decide +kernel)
    (List.mem_cons_self ..) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (EntryCheck.of_typedCheck (by cases s <;> decide +kernel)) (nextTwice_moduleReadback s)
    (by decide +kernel) (by decide +kernel) (of_decide_eq_true (by cases s <;> decide +kernel))
    (by cases s <;> decide +kernel)

/-- The entries of the module of `nextTwice` in its evaluation: `nextTwice` at the index 1, which
calls the target 0 twice, and `next` at the index 0, a `cases` on its argument with three value
alternatives (the witnesses that `body_ready?` finds). -/
abbrev nextTwiceEntries : List (Nat × BodyWitness) :=
  [(1, .call 0 (.call 0 .leaf)), (0, .cases [.value .leaf, .value .leaf, .value .leaf])]

/-- The call table of the module of `nextTwiceEntries` with no link: the call target `next`. -/
noncomputable def nextTwiceTargets :
    List (CallTarget nextTwice.certified.input.program
      (Closing.moduleLinkedFunctions
        (nextTwice.certified.input.membersAt (nextTwiceEntries.map Prod.fst)) [])) :=
  [CallTarget.mk `CertiLeanTest.Certify.Calls.next
    nextTwice.certified.callee.CertiLeanTest.Certify.Calls.next.input.identifier
    nextTwice.certified.callee.CertiLeanTest.Certify.Calls.next.input.function
    (by decide +kernel)
    (nextTwice.certified.callee.CertiLeanTest.Certify.Calls.next.input.function_mem
      (by decide +kernel))
    (Program.Certificate.definitionNamesNodup nextTwice.certified.input.programCertificate)]

/-- The members of the module of `nextTwiceEntries` are `nextTwiceMembers` (a kernel check). -/
theorem nextTwice_membersAt :
    nextTwice.certified.input.membersAt (nextTwiceEntries.map Prod.fst) = nextTwiceMembers := by
  validate_rfl

/-- **`calleesCheck` accepts the module of `nextTwice`** (one kernel evaluation): the header of
`nextTwice`'s input is that of `Config.lp64Facts`, the names of `nextTwice` and `next` are
distinct, and both pass the line-route test and the body validator under
`BodyProfile.everyRuntime`. -/
theorem nextTwice_calleesCheck :
    EntryCheck.Calls.calleesCheck nextTwice.certified.input nextTwiceEntries nextTwiceTargets =
      true := by
  decide +kernel

/-- **`nextTwice` returns at every runtime interface, from `calleesCheck`.** The call of
`nextTwice`'s function on the Clight value of every shade returns the Clight value of
`nextTwice s` (`returns_of_calleesCheck`), with no premise about a runtime interface. -/
theorem nextTwice_calleesReturns (s : Shade) :
    Returns nextTwice.certified.input.program nextTwice.certified.input.function
      [.uint8 s.ctorIdx.toUInt8] (.uint8 (nextTwice s).ctorIdx.toUInt8) :=
  EntryCheck.Calls.returns_of_calleesCheck (fun _ link => by cases link) nextTwice_calleesCheck
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (EntryCheck.of_typedCheck (by cases s <;> decide +kernel))
    (nextTwice_membersAt ▸ nextTwice_moduleReadback s)

/-- **The entry run of `nextTwice` at every runtime interface, from `calleesCheck`**
(`runs_of_calleesCheck`). -/
theorem nextTwice_calleesRuns (s : Shade) (temp : Clight.Ident) :
    ∀ program : CheckedProgram,
      program.input = EntryPointClight.zeroParameterProgram
        nextTwice.certified.input.program.input
        (LP64ClightContext.sourceIdentifier "certilean_entry")
        (EntryPointClight.callEntry nextTwice.certified.input.identifier temp
          nextTwice.certified.input.function [.uint8 s.ctorIdx.toUInt8]) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state (nextTwice s).ctorIdx.toUInt8.toUInt32 :=
  EntryCheck.Calls.runs_of_calleesCheck (fun _ link => by cases link) nextTwice_calleesCheck
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (EntryCheck.of_typedCheck (by cases s <;> decide +kernel))
    (nextTwice_membersAt ▸ nextTwice_moduleReadback s)
    (by decide +kernel) (by decide +kernel) (of_decide_eq_true (by cases s <;> decide +kernel))
    (by cases s <;> decide +kernel)

end CertiLeanTest.EndToEnd.EntryCheck.ModuleReturns
