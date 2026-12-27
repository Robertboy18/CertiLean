/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.ArrayPersistent.Sequence

/-!
# Publishing a record that contains a replicated array

The array initializer uses the contract of lean_mk_array. Its client and the forwarding
module use the ordinary dispatcher. They share the program and use the memory resulting
from each preceding call and publication. There is no lock acquisition claim.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Replicated

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall
open Publication

/-- The array publication and the record publication serve both a direct reader and
a forwarding module. Each call sees exactly the memory released by its predecessor. -/
theorem runRecord (input : Input) (read : input.ObjectColdRead)
    (middle : Input) (deep : middle.ObjectColdRead)
    (array : Input) (n tag : Nat) (info : CtorInfo) (k : Nat)
    (middleSame : middle.program = input.program)
    (middleFunction : middle.function = read.initFunction)
    (middleEmpty : middle.declaration.params.toList = [])
    (middleNoArgs : middle.function.parameters = [])
    (middleCells : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(read.name, read.slot, read.cell)] (fun _ => .int64) = true)
    (middleTyped : Direct.ofImpureType deep.declaration.type = .ok .leanObjectPointer)
    (arraySame : array.program = middle.program) (arrayFunction : array.function = deep.initFunction)
    (arrayEmpty : array.declaration.params.toList = []) (arrayNoArgs : array.function.parameters = [])
    (arrayCells : OnceStatics.cellsDefinedCheck middle.evaluation.lowered.definitions
      [(deep.name, deep.slot, deep.cell)] (fun _ => .int64) = true)
    (literal : Literal array n tag) (recordRun : Wrap middle deep n tag info k)
    (arrayClaim : CountedArrayModuleCallRefines array.program [array.declaration]
      array.function array.declaration array.code)
    (middleClaim : ModuleClaim middle [middle] [deep.entry])
    {initial : Memory.State}
    (initialized : Global.initialMemory input.program.input = some initial)
    {post : Memory.State → Prop}
    (after : ∀ next released,
      Ready input.program read initial next (sealedRecord n tag info k) 1 released → post released) :
    ∀ ghost, Run input.program (arrayRuntime input.program ghost) deep initial fun first =>
      Run input.program (dispatcher input.program) read first post := by
  have firstInit : Global.initialMemory middle.program.input = some initial := by
    rw [middleSame]; exact initialized
  have first := runArray middle deep array n tag arraySame arrayFunction arrayEmpty
    arrayNoArgs arrayCells literal arrayClaim firstInit
    (post := fun m => Run input.program (dispatcher input.program) read m post)
  rw [middleSame] at first
  refine first ?_
  intro firstWorld prepared firstReady
  exact runNext read middle [middle] [deep.entry] middleSame middleFunction middleEmpty
    middleNoArgs middleCells (fun _ => .heap 0) (by
      intro e h; obtain rfl := List.mem_singleton.mp h; exact .heap _ _ middleTyped)
    middleClaim firstReady.kept firstReady.relation firstReady.counts firstReady.warm
    recordRun (fun _ _ => recordKinds n tag info k)
    (markRecord n tag info k) initialized after

/-- A direct reader after the array and record publications. -/
def RecordRuns (input : Input) (read : input.ObjectColdRead)
    (middle : Input) (deep : middle.ObjectColdRead)
    (n tag : Nat) (info : CtorInfo) (k : Nat) : Prop :=
  (∃ rest, input.code = .let read.declaration rest) ∧
  (∃ rest, middle.code = .let deep.declaration rest) ∧ middle.program = input.program ∧
  ∃ initial, Global.initialMemory input.program.input = some initial ∧
    ∀ ghost, Run input.program (arrayRuntime input.program ghost) deep initial fun first =>
      Run input.program (dispatcher input.program) read first
        (Reader input read (sealedRecord n tag info k) 1)

/-- `RecordRuns input read middle deep n tag info k` holds when the code of `input` begins with the declaration of
`read` and that of `middle` with the declaration of `deep`; `middle` and `array` have the program of `input`, are the
initializers `read.initFunction` and `deep.initFunction`, and take no arguments; the cells of `read` and `deep` are
defined and the types of their declarations lower to `lean_object*`; `array` runs as `Literal array n tag` with its
counted-array claim, `middle` as `Wrap middle deep n tag info k` with its module claim; and `ReaderClaim input read`
holds. -/
theorem recordDirect (input : Input) (read : input.ObjectColdRead)
    (rest : Code .impure) (shape : input.code = .let read.declaration rest)
    (middle : Input) (deep : middle.ObjectColdRead) (middleTail : Code .impure)
    (array : Input) (n tag : Nat) (info : CtorInfo) (k : Nat)
    (mshape : middle.code = .let deep.declaration middleTail)
    (object : Direct.ofImpureType read.declaration.type = .ok .leanObjectPointer)
    (middleSame : middle.program = input.program)
    (middleFunction : middle.function = read.initFunction)
    (middleEmpty : middle.declaration.params.toList = [])
    (middleNoArgs : middle.function.parameters = [])
    (middleCells : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(read.name, read.slot, read.cell)] (fun _ => .int64) = true)
    (middleTyped : Direct.ofImpureType deep.declaration.type = .ok .leanObjectPointer)
    (arraySame : array.program = middle.program) (arrayFunction : array.function = deep.initFunction)
    (arrayEmpty : array.declaration.params.toList = []) (arrayNoArgs : array.function.parameters = [])
    (arrayCells : OnceStatics.cellsDefinedCheck middle.evaluation.lowered.definitions
      [(deep.name, deep.slot, deep.cell)] (fun _ => .int64) = true)
    (literal : Literal array n tag) (recordRun : Wrap middle deep n tag info k)
    (arrayClaim : CountedArrayModuleCallRefines array.program [array.declaration]
      array.function array.declaration array.code)
    (middleClaim : ModuleClaim middle [middle] [deep.entry])
    (reader : ReaderClaim input read) :
    RecordRuns input read middle deep n tag info k := by
  obtain ⟨initial, initialized⟩ := input.initialMemory_exists
  refine ⟨⟨rest, shape⟩, ⟨middleTail, mshape⟩, middleSame, initial, initialized, ?_⟩
  exact runRecord input read middle deep array n tag info k
    middleSame middleFunction middleEmpty middleNoArgs middleCells middleTyped arraySame
    arrayFunction arrayEmpty arrayNoArgs arrayCells literal recordRun arrayClaim middleClaim
    initialized (fun _ _ ready => readerOfReady object reader ready)

end CertiLean.EndToEnd.Closing.Replicated
