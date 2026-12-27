/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Concrete.Let.StringStep
public import CertiLean.Simulation.Concrete.Call.FrameEntry
public import CertiLean.Simulation.Concrete.Call.WarmLet

/-!
# Allocating literals in a program-rooted frame

`LocatedRecursiveWith.allocatingLiteralLetOfWordBoundary` (`Let/StringStep.lean`) is the step of a `let` of a
natural or string literal at the entry premise `FrameReady` (the initialized program globals beneath
the locals). This module removes this premise:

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
  with an object destination, at every runtime with the call of this literal and every
  program-rooted root frame, with no entry premise**: it extends a recursive simulation of the
  continuation to the `let`. This is the form of the steps of the framed body simulation
  (`FramedLocatedRecursive` is `LocatedRecursiveWith` at a root frame with no entry premise).
-/

@[expose] public section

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
destination, **at every runtime with the call of its literal and every program-rooted root frame,
with no entry premise**: it extends a recursive simulation of its continuation to the `let`, at
every invariant, result relation and Clight tail. A natural literal needs the word boundary and
allocator in the word interval and the call on its digits (`calls`) from `UInt64.size` on, a string
the calls of `StringRuntimeLayer` (`strings`). It is `allocatingLiteralLetOfWordBoundary` with the
continuation's entry premise `FrameReady` added (`append_entryPremises`) and the step's dropped (`drop_frameReady`). The string literals and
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
    (calls : ∀ value, literal = .nat value → ¬ value < UInt64.size → ∀ memory pointer,
      LiteralStringArgumentMemory memory pointer (toString value) →
        CstrToNatCall runtime memory pointer value fun _ => True)
    (strings : ∀ value, literal = .str value → Includes StringRuntimeLayer.Call runtime)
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
      clightTail :=
  drop_frameReady rooted
    (allocatingLiteralLetOfWordBoundary environment literalHeader literalRefinement finalMember
      wordBoundary allocator calls strings valueShape allocating objectType preserves
      (nextRecursive.append_entryPremises [FrameReady program _ targetLocals]))

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
