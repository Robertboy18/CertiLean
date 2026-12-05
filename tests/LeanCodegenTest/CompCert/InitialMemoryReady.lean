/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Concrete.Model

/-!
# The initial-memory premise is the readiness of the definition list

`InitialMemoryReady` is an abbreviation of `DefinitionsInitializersReady` on the completed global
environment. The first example is the exact statement of the retired
`initialMemoryReady_iff_definitionsInitializersReady`; the second is the old definition of
`InitialMemoryReady` (every variable's initializers aligned from offset 0, every address they take
resolved), equivalent to the new one, so the premise did not change.
-/

namespace LeanCodegenTest.CompCert.InitialMemoryReady

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Global

example (program : Clight.ProgramInput) :
    InitialMemoryReady program ↔
      DefinitionsInitializersReady
        (ofProgram program) program.definitions :=
  Iff.rfl

example (program : Clight.ProgramInput) :
    InitialMemoryReady program ↔
      let environment := ofProgram program
      ∀ identifier globalVariable,
        (identifier, .variable globalVariable) ∈ program.definitions →
          InitDataListAligned 0 globalVariable.initializers ∧
            InitDataAddressesResolved
              environment globalVariable.initializers := by
  constructor
  · intro ready _ identifier globalVariable member
    exact ready
      (identifier, .variable globalVariable) member
  · intro ready entry member
    rcases entry with ⟨identifier, definition⟩
    cases definition with
    | function function =>
        trivial
    | «variable» globalVariable =>
        exact ready identifier globalVariable member

end LeanCodegenTest.CompCert.InitialMemoryReady
