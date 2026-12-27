/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Ground.Represents
public import CertiLean.Simulation.Ground.SourceCalls

/-!
# The pointer global of a ground declaration refines its body

A simple ground declaration has no C function: its C is a pointer global to a static object
graph. `GroundRefines program cName globals P name functions` relates that global to the impure
body of `name` in `P`: in the initial memory of `program`, the block of the pointer global `cName`
holds at offset 0 a word that represents a ground value `V` (`Global.GroundRepresents`), and every
run of the body of `name` in the closed source semantics of `P`, from a state whose heap lies below
its next address, returns a value that is `V` in its final heap (`GroundSource`), when `globals`
gives every function that `functions` names the arity that `functions` gives it (`FunctionsAgree`).
`functions` maps the function of a closure value of the body to the C name and arity of its C
function; it is `fun _ => none` (the default) when no value of `V` is a closure.

* `GroundRefines.of_source`: the two facts at the same `V` give `GroundRefines`.

It holds for every program, pointer global, declaration list and name.
-/

@[expose] public section

namespace CertiLean.EmitC.ToClight

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Global (GroundRepresents initialMemory ofProgram)

/--
`GroundRefines program cName globals P name functions`: the initial memory of `program` exists, and
in it the block of the pointer global `cName` holds at offset 0 a word that represents a ground
value that every run of the impure body of `name` in the closed source semantics of `P` returns
(`GroundSource globals P name`, at `functions`).
-/
def GroundRefines (program : Clight.ProgramInput) (cName : String) (globals : GlobalInfo)
    (P : List (Decl .impure)) (name : Name)
    (functions : Name → Option (String × Nat) := fun _ => none) : Prop :=
  ∃ memory, initialMemory program = some memory ∧
    ∃ block word,
      (ofProgram program).findSymbol (LP64ClightContext.sourceIdentifier cName) = some block ∧
      memory.load .int64 block 0 = some word ∧
      ∃ ground, GroundRepresents memory (ofProgram program) word ground ∧
        GroundSource globals P name ground functions

/-- A pointer global that represents `ground` in the initial memory of `program`, for a body of
`name` whose runs return `ground`, refines that body. -/
theorem GroundRefines.of_source {program : Clight.ProgramInput} {cName : String}
    {globals : GlobalInfo} {P : List (Decl .impure)} {name : Name} {ground : GroundValue}
    {functions : Name → Option (String × Nat)}
    (represents :
      ∃ memory, initialMemory program = some memory ∧
        ∃ block word,
          (ofProgram program).findSymbol (LP64ClightContext.sourceIdentifier cName) =
            some block ∧
          memory.load .int64 block 0 = some word ∧
            GroundRepresents memory (ofProgram program) word ground)
    (source : GroundSource globals P name ground functions) :
    GroundRefines program cName globals P name functions :=
  let ⟨memory, initialized, block, word, found, load, holds⟩ := represents
  ⟨memory, initialized, block, word, found, load, ground, holds, source⟩

end CertiLean.EmitC.ToClight
