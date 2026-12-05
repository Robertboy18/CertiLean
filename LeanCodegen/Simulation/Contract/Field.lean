/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Call.Ctor

/-!
# Arguments of the generated object-field setter

`ObjectSetRuntime.SetterArguments` is the converted argument list of a generated
`lean_ctor_set` call, for either form the compiler emits as its third value: a captured
object (`FVarCallArguments`) or the result of the internal `lean_box(0)` helper
(`ErasedCallArguments`). The constructor-field steps (`Simulation/Concrete/Ctor/Set.lean`,
`Simulation/Concrete/Abi.lean`) consume it.
-/

namespace LeanCodegen.EmitC.ObjectSetRuntime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.ObjectSet
open LeanCodegen.EmitC.ObjectSetExecution
open LeanCodegen.EmitC.Simulation

/--
The exact converted setter argument list, independent of which compiler form
produced its third value.
-/
inductive SetterArguments
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (objectValue argumentValue : model.Value)
    (index : Nat)
    (memory : model.Memory) :
    List model.Value → Prop where
  | fvar
      {values : List model.Value}
      (arguments :
        FVarCallArguments model clightContext objectValue argumentValue
          index memory values) :
      SetterArguments model clightContext objectValue argumentValue index
        memory values
  | erased
      {values : List model.Value}
      (arguments :
        ErasedCallArguments model clightContext objectValue argumentValue
          index memory values) :
      SetterArguments model clightContext objectValue argumentValue index
        memory values

end LeanCodegen.EmitC.ObjectSetRuntime
