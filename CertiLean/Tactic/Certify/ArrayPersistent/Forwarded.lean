/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.ArrayPersistent.Record

/-!
# Published readers of records containing replicated arrays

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

/-- Read the record after all three checked initializers and publications. -/
def Runs (input : Input) (read : input.ObjectColdRead) (helper : Input)
    (prior : helper.ObjectColdRead) (middle : Input) (deep : middle.ObjectColdRead)
    (n tag : Nat) (info : CtorInfo) (k : Nat) : Prop :=
  (∃ rest, input.code = .let read.declaration rest) ∧
  (∃ rest, helper.code = .let prior.declaration rest) ∧
  (∃ rest, middle.code = .let deep.declaration rest) ∧
  helper.program = input.program ∧ middle.program = input.program ∧
  ∃ initial, Global.initialMemory input.program.input = some initial ∧
    ∀ ghost, Run input.program (arrayRuntime input.program ghost) deep initial fun first =>
      Run input.program (dispatcher input.program) prior first fun second =>
        Run input.program (dispatcher input.program) read second
          (Reader input read (sealedRecord n tag info k) 1)

/-- The input of each checked module is tied to the corresponding once initializer.
All three table checks use the actual definitions and slots of the common program. -/
theorem of_checked (input : Input) (read : input.ObjectColdRead)
    (rest : Code .impure) (shape : input.code = .let read.declaration rest)
    (init helper : Input) (prior : helper.ObjectColdRead) (helperTail : Code .impure)
    (middle : Input) (deep : middle.ObjectColdRead) (middleTail : Code .impure)
    (array : Input) (n tag : Nat) (info : CtorInfo) (k : Nat)
    (hshape : helper.code = .let prior.declaration helperTail)
    (mshape : middle.code = .let deep.declaration middleTail)
    (shared : helper.program = input.program)
    (same : init.program = input.program) (function : init.function = read.initFunction)
    (empty : init.declaration.params.toList = []) (noArgs : init.function.parameters = [])
    (cells : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(read.name, read.slot, read.cell)] (fun _ => .int64) = true)
    (typed : Direct.ofImpureType prior.declaration.type = .ok .leanObjectPointer)
    (forwarder : forwardErased? init.code = some helper.declaration.name)
    (body : helper.declaration.value = .code helper.code)
    (arity : helper.declaration.params.toList.length = 1)
    (load : readReturn? helper.code = some prior.name)
    (object : Direct.ofImpureType read.declaration.type = .ok .leanObjectPointer)
    (middleSame : middle.program = helper.program)
    (middleFunction : middle.function = prior.initFunction)
    (middleEmpty : middle.declaration.params.toList = [])
    (middleNoArgs : middle.function.parameters = [])
    (middleCells : OnceStatics.cellsDefinedCheck helper.evaluation.lowered.definitions
      [(prior.name, prior.slot, prior.cell)] (fun _ => .int64) = true)
    (middleTyped : Direct.ofImpureType deep.declaration.type = .ok .leanObjectPointer)
    (arraySame : array.program = middle.program) (arrayFunction : array.function = deep.initFunction)
    (arrayEmpty : array.declaration.params.toList = []) (arrayNoArgs : array.function.parameters = [])
    (arrayCells : OnceStatics.cellsDefinedCheck middle.evaluation.lowered.definitions
      [(deep.name, deep.slot, deep.cell)] (fun _ => .int64) = true)
    (literal : Literal array n tag) (recordRun : Wrap middle deep n tag info k)
    (arrayClaim : CountedArrayModuleCallRefines array.program [array.declaration]
      array.function array.declaration array.code)
    (middleClaim : ModuleClaim middle [middle] [deep.entry])
    (forwardClaim : ModuleClaim init [init, helper] [prior.entry])
    (reader : ReaderClaim input read) :
    Runs input read helper prior middle deep n tag info k := by
  obtain ⟨initial, initialized⟩ := input.initialMemory_exists
  have common := middleSame.trans shared
  have secondInit : Global.initialMemory helper.program.input = some initial := by
    rw [shared]; exact initialized
  refine ⟨⟨rest, shape⟩, ⟨helperTail, hshape⟩, ⟨middleTail, mshape⟩, shared, common,
    initial, initialized, ?_⟩
  let finish := Reader input read (sealedRecord n tag info k) 1
  let last := fun m => Run input.program (dispatcher input.program) read m finish
  have prepared := runRecord helper prior middle deep array n tag info k
    middleSame middleFunction middleEmpty middleNoArgs middleCells middleTyped arraySame
    arrayFunction arrayEmpty arrayNoArgs arrayCells literal recordRun arrayClaim middleClaim
    secondInit (post := last)
  rw [shared] at prepared
  refine prepared ?_
  intro secondWorld published ready
  exact forward read init helper prior same function empty noArgs cells typed forwarder body arity
    load forwardClaim object reader ready initialized

end CertiLean.EndToEnd.Closing.Replicated
