/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Let.Literal

/-!
# String-literal lets

The string-global obligations of a generated function: every string registered in
its final string table occurs as its global in the assembled program and has an
evaluable address.
-/

@[expose] public section

/-!
## Registered literal-string addresses

Natural and string literal calls share one occurrence-specific global
obligation: every entry in the exact final string table of the selected
generated function must evaluate to its complete-program address.
-/

namespace CertiLean.EmitC.Simulation

open CertiLean.CompCert.V318

/--
Every string registered in the exact final table of a generated function
occurs as its generated global in the assembled Clight program.
-/
def LiteralStringGlobalAvailable
    (program : Clight.ProgramInput)
    (clightContext : ToClight.Context)
    (functionStringTable : ToClight.StringTable) : Prop :=
  ∀ {value : String} {identifier : Clight.Ident},
    (value, identifier) ∈ functionStringTable.entries →
    ToClight.stringGlobal clightContext identifier value ∈
      program.definitions

/--
Every string registered in the exact final table of a generated function has
an evaluable address at each recursive local-allocation boundary.
-/
def LiteralStringAddressAvailable
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (function : Clight.Function)
    (functionStringTable : ToClight.StringTable) : Prop :=
  ∀ {locals : ClightSemantics.LocalEnvironment model}
      {temps : ClightSemantics.TempEnvironment model}
      {memory : model.Memory}
      {value : String}
      {identifier : Clight.Ident},
    (value, identifier) ∈ functionStringTable.entries →
    ClightSemantics.FunctionEntry1LocalAllocation model function locals →
    ∃ block,
      locals identifier = none ∧
      ClightSemantics.EvalExpr model locals temps memory
        (LiteralStringLowering.clightExpr clightContext value identifier)
        (model.pointerValue block model.zeroOffset)

end CertiLean.EmitC.Simulation
