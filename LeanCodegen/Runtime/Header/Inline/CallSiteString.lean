/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.Claim.StringData
import LeanCodegen.Runtime.Header.Inline.CallSiteFrom

/-!
# The calls of `lean_mk_string_unchecked` and `lean_string_data` as owned-call steps

* `StringRuntimeLayer.Call.objectAllocationMemory`: every call of the string runtime layer
  (`StringRuntimeLayer.Call`) has the memory effect of one fresh object
  (`ObjectAllocationMemory`): it preserves the blocks of the calling memory, and the frontier
  block of the calling memory is valid after it.
* `CallsReturnOwned.stringLiteral`: at the string model runtime
  `StringModelRuntimeLayer.extend base`, a call of `lean_mk_string_unchecked` on a generated
  literal is a step of `CallsReturnOwned` at every owned set, for every literal whose size fits in
  64 bits. The state after the call has the allocation equation of the model
  (`stringAllocationMemory`), the one-object memory effect of the call
  (`StringModelRuntimeLayer.Call.stringLayer`, then
  `StringRuntimeLayer.Call.objectAllocationMemory`) and the fresh string `stringRep.Fresh`
  (`stringAllocationMemory_fresh`) at the result pointer `.pointer memory.nextBlock 0`, which the
  call stores into its result temporary.
* `CallsReturnOwned.stringData`: at the `lean_string_data` model runtime
  `StringDataRuntimeLayer.extend base`, a call of `lean_string_data` (`String.toList`) on an owned
  string object whose count the drop of `lean_dec_ref` keeps (`RcModel.decRef rc = some rc'`: a
  persistent count, a count above 1, a thread-shared count other than `-1`) is a step of
  `CallsReturnOwned`, for every string. The state after the call has the release of the string
  (`DecRefRuntimeLayer.Release`, a store of its count or no write) and the list of
  `StringDataRuntimeLayer.stringDataChars text` (the first `text.length % 2 ^ 32` characters of
  `text.toList`, which below `2 ^ 32` characters are `text.toList`: `stringDataChars_of_lt`) built
  from the memory of the release (`stringDataMemory`, `stringDataValue`), held by
  `Encoding.list Encoding.char` and fresh (`MemRep.Fresh`) when that list is not empty. A string
  whose release frees it (count 1, or a thread-shared `-1`) has no model call
  (`StringDataRuntimeLayer.Call`), so the step does not cover it.

Like every step of `CallsReturnOwned`, each step is a frame statement: the call preserves the
blocks of the calling memory outside `owned` (`PreservesBlocksOutside`). The call of
`lean_mk_string_unchecked` preserves every block of the calling memory (`ObjectAllocationMemory`);
the call of `lean_string_data` may store the count of the owned string, so it preserves only the
blocks outside `owned`. Neither step states anything about the ownership of the string or about
the validity of the result beyond `stringRep.Fresh` (or `MemRep.Fresh` of the list) in the memory
right after the call, or about the machine code of `lean_mk_string_unchecked` or
`lean_string_data`: the models of those calls are the string model layer
(`StringModelRuntimeLayer.Call`, `LeanCodegen/Source/Claim/Fresh.lean`) and the `lean_string_data`
model layer (`StringDataRuntimeLayer.Call`, `LeanCodegen/Source/Claim/StringData.lean`).
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.StringRuntimeLayer

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete

/-- **The memory effect of a string call.** Every call of the string runtime layer has the memory
effect of one fresh object (`ObjectAllocationMemory`): the blocks of the calling memory are
preserved, the frontier block of the calling memory is valid after the call, and the frontier
moves by one block. -/
theorem Call.objectAllocationMemory {base : Runtime.Interface}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call : Call base external arguments memory trace result finalMemory) :
    ObjectAllocationMemory memory finalMemory := by
  cases call with
  | string _ _ _ _ _ _ transition => exact transition

end LeanCodegen.CompCert.V318.Concrete.Runtime.StringRuntimeLayer

namespace LeanCodegen.Runtime.Header.Inline

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.ClightSemantics
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.Source.Claim

/-- **The call of `lean_mk_string_unchecked` over the string model layer.** At the runtime
`StringModelRuntimeLayer.extend base`, let `identifier` name the external definition of
`lean_mk_string_unchecked`. When from every state of `S` the arguments `args` evaluate to
`[.pointer block 0, byteValue, lengthValue]` for a generated literal `text` at `block`
(`LiteralStringArgumentMemory`, `StringArgumentValues`) whose string object fits in 64 bits, and
every memory `finalMemory` that is the model allocation of `text` from the calling memory
(`stringAllocationMemory`), with the memory effect of one fresh object
(`ObjectAllocationMemory`) and a fresh string `text` at `.pointer memory.nextBlock 0`
(`stringRep.Fresh`), gives with that pointer in `result` a state of `S'`, from which the pending
statements return `w`, then the call followed by `pending` returns `w` from every state of `S`, at
every owned set. -/
theorem CallsReturnOwned.stringLiteral {program : CheckedProgram}
    {base : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment (clightModel program (StringModelRuntimeLayer.extend base))}
    {owned : Concrete.Block → Prop} {result : Option Clight.Ident}
    {identifier : Clight.Ident} {argumentTypes : List Clight.CType} {resultType : Clight.CType}
    {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement}
    {S S' : Memory.State →
      (Clight.Ident → Clight.CType →
        Option (clightModel program (StringModelRuntimeLayer.extend base)).Value) →
        TempEnvironment (clightModel program (StringModelRuntimeLayer.extend base)) → Prop}
    {w : (clightModel program (StringModelRuntimeLayer.extend base)).Value}
    (target : ExternalTarget program function identifier
      (LiteralCallExecution.stringExternal LP64ClightContext.context)
      argumentTypes resultType convention)
    (hargs : ∀ memory var temps, S memory var temps →
      ∃ (block : Concrete.Block) (byteValue lengthValue : Concrete.Value) (text : String),
        evalArgs? (clightModel program (StringModelRuntimeLayer.extend base)) var temps memory
            args argumentTypes =
              some [.pointer block Concrete.Offset.zero, byteValue, lengthValue] ∧
          LiteralStringArgumentMemory memory (.pointer block Concrete.Offset.zero) text ∧
          StringArgumentValues text byteValue lengthValue ∧
          stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size ∧
          ∀ finalMemory,
            stringAllocationMemory memory block 0 text.utf8ByteSize text.length =
                some finalMemory →
              ObjectAllocationMemory memory finalMemory →
              stringRep.Fresh memory finalMemory text
                (.pointer memory.nextBlock Concrete.Offset.zero) →
              S' finalMemory var
                (setOptionalTemp result (.pointer memory.nextBlock Concrete.Offset.zero) temps))
    (hrest : CallsReturnOwned program (StringModelRuntimeLayer.extend base) function locals owned
      .skip pending S' w) :
    CallsReturnOwned program (StringModelRuntimeLayer.extend base) function locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending S w :=
  .externalPreserving target (fun memory var temps hS => by
    obtain ⟨block, byteValue, lengthValue, text, evaluated, argumentMemory, argumentValues, fits,
      next⟩ := hargs memory var temps hS
    obtain ⟨block', finalMemory, pointer_eq, allocated, fresh⟩ :=
      stringAllocationMemory_fresh argumentMemory fits
    simp only [Value.pointer.injEq, and_true] at pointer_eq
    subst pointer_eq
    have call := StringModelRuntimeLayer.Call.string (base := base) argumentMemory argumentValues
      allocated
    have transition := call.stringLayer.objectAllocationMemory
    exact ⟨_, evaluated, base.emptyTrace, finalMemory, _, transition.preservesExistingBlocks,
      Or.inr call, next finalMemory allocated transition fresh⟩) hrest

/-- **The call of `lean_string_data` over its model layer, on a string that the drop keeps.** At
the runtime `StringDataRuntimeLayer.extend base`, let `identifier` name the external definition of
`lean_string_data`. When from every state of `S` the arguments `args` evaluate to
`[.pointer block 0]` for an owned string object `text` at `block` (`stringRep.holds`) whose count
`rc` the drop of `lean_dec_ref` keeps (`RcModel.decRef rc = some rc'`) and whose count word is
writable, and every memory `released` of that release (`DecRefRuntimeLayer.Release`) gives, with
the list of `StringDataRuntimeLayer.stringDataChars text` built from it in `result` (held by
`Encoding.list Encoding.char`, and fresh from `released` when that list is not empty), a state of
`S'`, from which the pending statements return `w`, then the call followed by `pending` returns
`w` from every state of `S`. The memory after the call preserves every block outside `owned`: the
release writes only the count of the owned string, and the cells of the list are new blocks. -/
theorem CallsReturnOwned.stringData {program : CheckedProgram}
    {base : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment (clightModel program (StringDataRuntimeLayer.extend base))}
    {owned : Concrete.Block → Prop} {result : Option Clight.Ident}
    {identifier : Clight.Ident} {argumentTypes : List Clight.CType} {resultType : Clight.CType}
    {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement}
    {S S' : Memory.State →
      (Clight.Ident → Clight.CType →
        Option (clightModel program (StringDataRuntimeLayer.extend base)).Value) →
        TempEnvironment (clightModel program (StringDataRuntimeLayer.extend base)) → Prop}
    {w : (clightModel program (StringDataRuntimeLayer.extend base)).Value}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (target : ExternalTarget program function identifier
      (StringDataRuntimeLayer.stringDataExternal LP64ClightContext.context)
      argumentTypes resultType convention)
    (hargs : ∀ memory var temps, S memory var temps →
      ∃ (block : Concrete.Block) (text : String) (rc rc' : Int32),
        evalArgs? (clightModel program (StringDataRuntimeLayer.extend base)) var temps memory
            args argumentTypes = some [.pointer block Concrete.Offset.zero] ∧
          owned block ∧
          stringRep.holds memory text (.pointer block Concrete.Offset.zero) ∧
          DecRef.CountAt memory block Concrete.Offset.zero rc ∧
          LeanCodegen.Runtime.RcModel.decRef rc = some rc' ∧
          memory.validAccess .int32 block 0 .writable = true ∧
          ∀ released, DecRefRuntimeLayer.Release memory block released →
            (MemRep.image projectionIds (Encoding.list Encoding.char)).holds
                (StringDataRuntimeLayer.stringDataMemory text released)
                (StringDataRuntimeLayer.stringDataChars text)
                (StringDataRuntimeLayer.stringDataValue text released) →
            (StringDataRuntimeLayer.stringDataChars text ≠ [] →
              (MemRep.image projectionIds (Encoding.list Encoding.char)).Fresh released
                (StringDataRuntimeLayer.stringDataMemory text released)
                (StringDataRuntimeLayer.stringDataChars text)
                (StringDataRuntimeLayer.stringDataValue text released)) →
            S' (StringDataRuntimeLayer.stringDataMemory text released) var
              (setOptionalTemp result (StringDataRuntimeLayer.stringDataValue text released)
                temps))
    (hrest : CallsReturnOwned program (StringDataRuntimeLayer.extend base) function locals owned
      .skip pending S' w) :
    CallsReturnOwned program (StringDataRuntimeLayer.extend base) function locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending S w :=
  .external target (fun memory var temps hS => by
    obtain ⟨block, text, rc, rc', evaluated, inside, string, count, dropped, writable, next⟩ :=
      hargs memory var temps hS
    obtain ⟨released, release, effect⟩ :=
      DecRefRuntimeLayer.exists_release_of_decRef count writable dropped
    have kept : memory.PreservesBlocksOutside owned released := by
      rcases effect with stored | ⟨-, rfl⟩
      · exact (Memory.State.PreservesBlocksOutside.refl owned memory).store (.inr inside) stored
      · exact Memory.State.PreservesBlocksOutside.refl owned _
    exact ⟨_, evaluated, base.emptyTrace, _, _,
      kept.trans ((HeapImage.preservesExistingBlocks_target _ released).outside owned),
      Or.inr (.data string release),
      next released release
        (Encoding.list_holds_ofList projectionIds Char.toNat (fun _ _ h => Char.toNat_inj.mp h)
          (StringDataRuntimeLayer.stringDataChars text)
          (fun c _ => StringDataRuntimeLayer.toNat_lt_smallNatBound c) released)
        (fun nonempty => Encoding.list_fresh_ofList projectionIds Char.toNat
          (fun _ _ h => Char.toNat_inj.mp h) (StringDataRuntimeLayer.stringDataChars text) nonempty
          (fun c _ => StringDataRuntimeLayer.toNat_lt_smallNatBound c) released)⟩) hrest

end LeanCodegen.Runtime.Header.Inline
