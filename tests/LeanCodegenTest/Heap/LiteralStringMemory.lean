/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Abi

/-!
# The retired literal-call string-memory wrappers

Each `example` below states one of the retired
`LiteralCallExecution.CstrArgumentExecution.literalStringMemory` and
`LiteralCallExecution.StringArgumentExecution.literalStringMemory`, proved by one application of
`literalStringArgumentMemory_of_address` (Simulation/Concrete/Abi.lean) to the absent local and the
address evaluation of its argument.
-/

namespace LeanCodegenTest.Heap.LiteralStringMemory

open LeanCodegen
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC

/-- The statement of the retired
`LiteralCallExecution.CstrArgumentExecution.literalStringMemory`. -/
example
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (context : ToClight.Context)
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {value : String}
    {identifier : Clight.Ident}
    (argument :
      LiteralCallExecution.CstrArgumentExecution
        (clightModel program runtime) context locals temps memory
        value identifier)
    (baseline :
      Global.ProgramMemoryBaseline program.input memory)
    (namesNodup :
      (program.input.definitions.map Prod.fst).Nodup)
    (member :
      ToClight.stringGlobal context identifier value ∈
        program.input.definitions) :
    LiteralStringArgumentMemory memory argument.pointerValue value :=
  literalStringArgumentMemory_of_address
    program runtime context baseline namesNodup member
    argument.localAbsent argument.pointer

/-- The statement of the retired
`LiteralCallExecution.StringArgumentExecution.literalStringMemory`. -/
example
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (context : ToClight.Context)
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {value : String}
    {identifier : Clight.Ident}
    (argument :
      LiteralCallExecution.StringArgumentExecution
        (clightModel program runtime) context locals temps memory
        value identifier)
    (baseline :
      Global.ProgramMemoryBaseline program.input memory)
    (namesNodup :
      (program.input.definitions.map Prod.fst).Nodup)
    (member :
      ToClight.stringGlobal context identifier value ∈
        program.input.definitions) :
    LiteralStringArgumentMemory memory argument.pointerValue value :=
  literalStringArgumentMemory_of_address
    program runtime context baseline namesNodup member
    argument.localAbsent argument.pointer

end LeanCodegenTest.Heap.LiteralStringMemory
