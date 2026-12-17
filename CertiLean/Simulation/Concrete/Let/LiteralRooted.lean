/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Let.StringStep
import CertiLean.Simulation.Concrete.Call.FrameEntry
import CertiLean.Simulation.Concrete.Call.WarmLet

/-!
# Allocating literals in a program-rooted frame, at every runtime with the literal layers

`LocatedRecursiveWith.allocatingLiteralLetOfWordBoundary` (`Let/StringStep.lean`) is the step of a `let` of a
natural or string literal over the stack `LiteralRuntimeLayer.extend base`, at the entry premise
`FrameReady` (the initialized program globals beneath the locals). This module removes both
restrictions; only a natural value in the word interval requires its checked boundary and allocator:

* `CstrToNatRuntimeLayer.Includes` and `StringRuntimeLayer.Includes`: every rule of the
  `lean_cstr_to_nat` (resp. `lean_mk_string_unchecked`) layer, read at the trace type of a
  runtime, is an external call of it (`Runtime.Includes`); `includes_extend`, `Includes.lift` and
  `extend_eq_of_includes` as for the other layers (`Layers/Includes.lean`), and
  `LiteralRuntimeLayer.extend_eq_of_includes`: a runtime that includes both is its own literal
  stack, so a statement at `LiteralRuntimeLayer.extend runtime` holds at `runtime`;
  `LiteralRuntimeLayer.includes_extend` is the instance of the stack itself.
* `Global.ProgramRooted input reserved allocation memory`: `memory` preserves the initialized
  memory of the complete program `input` (`ProgramMemoryBaseline`), whose valid blocks are all
  `reserved`. It is a premise of caller worlds in the sense of `Call/WarmLet.lean`: it passes to
  later worlds (`ProgramRooted.warmTransport`) and larger reserved sets
  (`ProgramRooted.warmMono`), so `ProgramRooted.warmRoot` gives `WarmRoot` from the root; it holds
  at the initialized memory with its own valid blocks reserved (`ProgramRooted.atInitial`).
* `ProgramRooted.frameReady`: at a root frame whose root is program-rooted, every located entry
  (whose locals are not reserved and whose memory preserves the reserved blocks of the root) has
  `FrameReady`; so `LocatedRecursiveWith.drop_frameReady` drops the entry premise `FrameReady`.
* `LocatedRecursiveWith.allocatingLiteralLetRootedOfWordBoundary`: **a `let` of every natural or string literal
  with an object destination, at every runtime that includes the decimal and string layers (and the word allocator when needed), and every
  program-rooted root frame, with no entry premise**: it extends a recursive simulation of the
  continuation to the `let`. This is the form of the steps of the framed body simulation
  (`FramedLocatedRecursive` is `LocatedRecursiveWith` at a root frame with no entry premise).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.CstrToNatRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- Every decimal-natural rule, read at the trace type of `runtime`, is an external call of
`runtime`. -/
def Includes (runtime : Runtime.Interface) : Prop :=
  Runtime.Includes (CstrToNatRuntimeLayer.Call ·) runtime

/-- A decimal-natural rule read at `externalUnion runtime added` is one read at `runtime`. -/
theorem call_transported : Runtime.Transported (CstrToNatRuntimeLayer.Call ·) := by
  intro runtime added external arguments memory trace result finalMemory call
  cases call with
  | immediate argumentMemory small external_eq arguments_eq trace_eq result_eq finalMemory_eq =>
      exact .immediate argumentMemory small external_eq arguments_eq trace_eq result_eq
        finalMemory_eq
  | mpz argumentMemory large external_eq arguments_eq trace_eq result_eq transition =>
      exact .mpz argumentMemory large external_eq arguments_eq trace_eq result_eq transition

/-- The extended interface includes the decimal-natural rules. -/
theorem includes_extend (base : Runtime.Interface) :
    CstrToNatRuntimeLayer.Includes (CstrToNatRuntimeLayer.extend base) :=
  includes_externalUnion call_transported base

/-- Adding further rules to a runtime keeps the decimal-natural rules. -/
theorem Includes.lift {runtime : Runtime.Interface}
    (includes : CstrToNatRuntimeLayer.Includes runtime)
    (added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop) :
    CstrToNatRuntimeLayer.Includes (externalUnion runtime added) :=
  Runtime.Includes.lift call_transported includes added

/-- Extending a runtime that already includes the decimal-natural rules gives back the same
runtime. -/
theorem extend_eq_of_includes {runtime : Runtime.Interface}
    (includes : CstrToNatRuntimeLayer.Includes runtime) :
    CstrToNatRuntimeLayer.extend runtime = runtime :=
  Runtime.Includes.externalUnion_eq (rules := (CstrToNatRuntimeLayer.Call ·)) includes

end CertiLean.CompCert.V318.Concrete.Runtime.CstrToNatRuntimeLayer

namespace CertiLean.CompCert.V318.Concrete.Runtime.StringRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- Every string-construction rule, read at the trace type of `runtime`, is an external call of
`runtime`. -/
def Includes (runtime : Runtime.Interface) : Prop :=
  Runtime.Includes (StringRuntimeLayer.Call ·) runtime

/-- A string-construction rule read at `externalUnion runtime added` is one read at
`runtime`. -/
theorem call_transported : Runtime.Transported (StringRuntimeLayer.Call ·) := by
  intro runtime added external arguments memory trace result finalMemory call
  cases call with
  | string argumentMemory argumentValues external_eq arguments_eq trace_eq result_eq transition =>
      exact .string argumentMemory argumentValues external_eq arguments_eq trace_eq result_eq
        transition

/-- The extended interface includes the string-construction rules. -/
theorem includes_extend (base : Runtime.Interface) :
    StringRuntimeLayer.Includes (StringRuntimeLayer.extend base) :=
  includes_externalUnion call_transported base

/-- Adding further rules to a runtime keeps the string-construction rules. -/
theorem Includes.lift {runtime : Runtime.Interface}
    (includes : StringRuntimeLayer.Includes runtime)
    (added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop) :
    StringRuntimeLayer.Includes (externalUnion runtime added) :=
  Runtime.Includes.lift call_transported includes added

/-- Extending a runtime that already includes the string-construction rules gives back the same
runtime. -/
theorem extend_eq_of_includes {runtime : Runtime.Interface}
    (includes : StringRuntimeLayer.Includes runtime) :
    StringRuntimeLayer.extend runtime = runtime :=
  Runtime.Includes.externalUnion_eq (rules := (StringRuntimeLayer.Call ·)) includes

end CertiLean.CompCert.V318.Concrete.Runtime.StringRuntimeLayer

namespace CertiLean.CompCert.V318.Concrete.Runtime.LiteralRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The literal stack includes both literal layers. -/
theorem includes_extend (base : Runtime.Interface) :
    CstrToNatRuntimeLayer.Includes (LiteralRuntimeLayer.extend base) ∧
      StringRuntimeLayer.Includes (LiteralRuntimeLayer.extend base) :=
  ⟨CstrToNatRuntimeLayer.includes_extend _,
    (StringRuntimeLayer.includes_extend base).lift _⟩

/-- A runtime that includes the decimal and string layers is its own literal stack. -/
theorem extend_eq_of_includes {runtime : Runtime.Interface}
    (cstr : CstrToNatRuntimeLayer.Includes runtime)
    (string : StringRuntimeLayer.Includes runtime) :
    LiteralRuntimeLayer.extend runtime = runtime := by
  unfold LiteralRuntimeLayer.extend
  rw [StringRuntimeLayer.extend_eq_of_includes string,
    CstrToNatRuntimeLayer.extend_eq_of_includes cstr]

end CertiLean.CompCert.V318.Concrete.Runtime.LiteralRuntimeLayer

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- `ProgramRooted input reserved allocation memory`: `memory` preserves the initialized memory of
the complete program `input`, and every block valid in that initialized memory is `reserved`. The
world `allocation` is not constrained; the argument gives the shape of a premise of caller
worlds. -/
def ProgramRooted (input : Clight.ProgramInput) (reserved : Block → Prop)
    (_allocation : BlockAllocation) (memory : Memory.State) : Prop :=
  ∃ baseline : ProgramMemoryBaseline input memory,
    ∀ block, baseline.initialMemory.validBlock block → reserved block

namespace ProgramRooted

variable {input : Clight.ProgramInput}

/-- The initialized memory, with its own valid blocks reserved, is program-rooted. -/
theorem atInitial {memory : Memory.State} (initialized : Global.initialMemory input = some memory)
    (allocation : BlockAllocation) :
    ProgramRooted input memory.validBlock allocation memory :=
  ⟨ProgramMemoryBaseline.atInitial initialized, fun _ valid => valid⟩

/-- A memory that preserves the `reserved` blocks of a program-rooted memory is program-rooted. -/
theorem preserve {reserved : Block → Prop} {allocation : BlockAllocation}
    {memory later : Memory.State} (rooted : ProgramRooted input reserved allocation memory)
    (preserved : memory.PreservesReservedBlocks reserved later) (laterAllocation : BlockAllocation) :
    ProgramRooted input reserved laterAllocation later :=
  let ⟨baseline, covered⟩ := rooted
  ⟨baseline.preserveReserved (preserved.mono covered), covered⟩

/-- `ProgramRooted` passes to later worlds. -/
theorem warmTransport : WarmTransport (ProgramRooted input) :=
  fun _ _ laterAllocation _ _ rooted _ preserved => rooted.preserve preserved laterAllocation

/-- `ProgramRooted` passes to larger sets of reserved blocks. -/
theorem warmMono : WarmMono (ProgramRooted input) :=
  fun _ _ _ _ larger rooted =>
    let ⟨baseline, covered⟩ := rooted
    ⟨baseline, fun block valid => larger block (covered block valid)⟩

/-- A program-rooted root gives `WarmRoot` of `ProgramRooted`. -/
theorem warmRoot {reserved : Block → Prop} {rootAllocation : BlockAllocation}
    {rootMemory : Memory.State} (rooted : ProgramRooted input reserved rootAllocation rootMemory) :
    WarmRoot (ProgramRooted input) reserved rootAllocation rootMemory :=
  ⟨warmTransport, warmMono, rooted⟩

/-- At a program-rooted root, every memory that preserves the `reserved` blocks of the root, with
locals none of whose blocks is `reserved`, has the complete-program frame `FrameReady`. -/
theorem frameReady {program : CheckedProgram} {runtime : Runtime.Interface}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {reserved : Block → Prop} {rootAllocation : BlockAllocation} {rootMemory : Memory.State}
    (rooted : ProgramRooted program.input reserved rootAllocation rootMemory)
    (unreserved :
      ∀ {identifier block type}, targetLocals identifier = some (block, type) → ¬ reserved block)
    {targetMemory : Memory.State}
    (preserved : rootMemory.PreservesReservedBlocks reserved targetMemory)
    (allocation : BlockAllocation) (sourceState : CertiLean.Runtime.State) :
    FrameReady program runtime targetLocals allocation sourceState targetMemory :=
  let ⟨baseline, covered⟩ := rooted.preserve preserved allocation
  ⟨{ initialMemory := baseline.initialMemory
     initialized := baseline.initialized
     preservation := baseline.preservation
     localFresh := fun lookup valid => unreserved lookup (covered _ valid) }⟩

end ProgramRooted

end CertiLean.CompCert.V318.Concrete.Global

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace LocatedRecursiveWith

/-- At a program-rooted root frame `⟨reserved, rootMemory, returnType⟩`, the entry premise
`FrameReady` holds at every located entry (`ProgramRooted.frameReady`), so a `LocatedRecursiveWith`
at that one entry premise is one with no entry premise. -/
theorem drop_frameReady
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {reserved : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    (rooted : Global.ProgramRooted program.input reserved rootAllocation rootMemory)
    (recursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation code clightTail root
        [FrameReady program runtime targetLocals]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation code clightTail root :=
  LocatedRecursiveWith.intro fun premises located typed holds extension preserved execution =>
    recursive.elim_entryPremise premises located
      (rooted.frameReady premises.2.2.2 preserved _ _) typed holds extension preserved execution

/--
**A `let` of every allocating literal** (a natural number or a string) with an object-represented
destination, **at every runtime that includes the `lean_cstr_to_nat` and
`lean_mk_string_unchecked` layers, with the word boundary and allocator required only in the word interval,
and every program-rooted root frame, with no entry premise**:
it extends a recursive simulation of its continuation to the `let`, at every invariant, result
relation and Clight tail. It is `allocatingLiteralLetOfWordBoundary` at the runtime itself
(`LiteralRuntimeLayer.extend_eq_of_includes`), with the continuation's entry premise `FrameReady`
added (`append_entryPremises`) and the step's dropped (`drop_frameReady`). The string literals and
decimal strings of the function lie in the final string table of the certificate (`finalMember`).
-/
theorem allocatingLiteralLetRootedOfWordBoundary
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    (cstr : CstrToNatRuntimeLayer.Includes runtime)
    (string : StringRuntimeLayer.Includes runtime)
    (rooted : Global.ProgramRooted program.input reserved rootAllocation rootMemory)
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (finalMember :
      ∀ entry, entry ∈ lowered.stringTable.entries →
        entry ∈ certified.clight.lowered.stringTable.entries)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    (wordBoundary : ∀ value, literal = .nat value → ¬ value < UInt32.size →
      value < UInt64.size → WordProgramBoundary program)
    (allocator : ∀ value, literal = .nat value → ¬ value < UInt32.size →
      value < UInt64.size → Includes WordNatRuntimeLayer.Call runtime)
    (valueShape : declaration.value = .lit literal)
    (allocating : (∃ value, literal = .nat value) ∨ ∃ value, literal = .str value)
    (objectType : Direct.isObjectType declaration.type = true)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation next clightTail) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
      clightTail := by
  obtain ⟨base, rfl⟩ : ∃ base, LiteralRuntimeLayer.extend base = runtime :=
    ⟨runtime, LiteralRuntimeLayer.extend_eq_of_includes cstr string⟩
  exact drop_frameReady rooted
    (allocatingLiteralLetOfWordBoundary environment literalHeader literalRefinement finalMember
      wordBoundary allocator valueShape allocating objectType preserves
      (nextRecursive.append_entryPremises [FrameReady program _ targetLocals]))

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
