/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Rows.Int.ArithClosing

/-!
# Arithmetic with the caller's table of digits

Every entry world supplies a table. Its headed reading is used for incoming MPZs,
every contract in the body, and the result tie. The caller provides the initial
tie. The runtime supplies an outcome of each applicable contract part.
It may choose among several admissible memories.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC

namespace CertiLean.EndToEnd

/-- All callers whose memory ties to their supplied digit table. -/
def ArithDigits (entries : List Contract.Entry)
    (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (runtime : Runtime.Interface),
    DataRuntimeIncludes runtime program ids →
    ContractLayer.IncludesOf Contract.layerRegistry runtime entry.digits.ghost →
    ContractLayer.IncludesOf entries runtime entry.digits.ghost →
    ContractCallRefinesAt entry entry.digits.ghost runtime program ids function declaration code

/-- Natural arithmetic over the LP64 dispatcher. -/
def NatArithDigits (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ArithDigits Contract.NatArith.family.entries program dispatcherIds function declaration code

/-- Integer arithmetic over the LP64 dispatcher. -/
def IntArithDigits (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ArithDigits Contract.IntArith.family.entries program dispatcherIds function declaration code

local notation "headerIds" => Program.GeneratedMainInlineHeader.identifiers.projection

/-- Natural arithmetic with the inline closure header. -/
def HeaderNatArithDigits (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ArithDigits Contract.NatArith.family.entries program headerIds function declaration code

/-- Integer arithmetic with the inline closure header. -/
def HeaderIntArithDigits (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ArithDigits Contract.IntArith.family.entries program headerIds function declaration code

/-- The contract model is one instance of the data-layer interface. Specializing
the general body at this instance recovers the original entry-heap certificate. -/
theorem arithModelData (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers)
    (entries : List Contract.Entry) (ghost : MpzGhost) :
    let base := DataRuntime dispatcherBase program ids
    DataRuntimeIncludes (ContractLayer.extend
      (externalUnion base (ContractLayer.Call entries ghost base)) ghost) program ids :=
  ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).lift _

end CertiLean.EndToEnd
