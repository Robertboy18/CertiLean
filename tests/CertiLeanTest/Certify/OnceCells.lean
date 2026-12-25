/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Once
import CertiLean.Tactic.Certify.Certify

/-!
# Once reads at any position of a body

The once route of certify (`Tactic.Certify.Once`) certifies a body with once reads at any `let`
and in every arm of its `cases`: the validator's node `once i` (`BodyModule.checkOnceRead`)
checks a read against the once target `i` of the module, and `f.certified.refines` holds at the
table `f.certified.cells` of every closed term the body reads
(`Closing.Input.CalleeEntryReady.onceCellsCallRefines`): compiler IR → C refinement under the premise
`OnceStatics.Warm` of the caller world, for the family of all bodies whose nodes the validator
takes. Two first targets of the corpus, made in this module as `certilean` takes only
functions compiled in its own module:

* `boolToInt` is `Bool.toInt` (Init.Data.Bool, `cond b 1 0`): its body reads the closed terms of
  the integers `1` and `0` through `lean_obj_once` (lean.h:3821-3826), one in each arm of its
  `cases`. `boolToInt_refines` is the claim at every assignment of heap objects to the two
  closed terms.
* `Signal.toInt32` is `Std.Async.Signal.toInt32` (Std.Async.Signal) on three signals: its body
  reads the closed term of an `Int32` through `lean_uint32_once` (lean.h:3830-3871) in each of
  the three arms of its `cases`. `signal_refines` is the claim at every assignment of words to
  the three slots.

A read whose cell is not in the table stays refused: the validator's node `once i` is `false` at
a module with no target `i`, and at a target of another closed term, for every module, callee and
`let` (the two `example`s below). `Signal22.toInt32` is `Std.Async.Signal.toInt32` with its 22
signals: its recording, which holds its 22 closed terms, is within `Once.maxDeclarations`, and
`Signal22.toInt32.certified.refines` is the claim at the 22 once reads of its body.
-/

namespace OnceCells

/-- As `Bool.toInt` of Init.Data.Bool. -/
def boolToInt (b : Bool) : Int := cond b 1 0

/-- Three signals of `Std.Async.Signal`. -/
inductive Signal where
  | sighup
  | sigint
  | sigterm

/-- As `Std.Async.Signal.toInt32` on three signals. -/
def Signal.toInt32 : Signal → Int32
  | .sighup => 1
  | .sigint => 2
  | .sigterm => 15

/-- The 22 signals of `Std.Async.Signal`. -/
inductive Signal22 where
  | sighup | sigint | sigquit | sigtrap | sigabrt | sigusr1 | sigusr2 | sigalrm | sigterm
  | sigchld | sigcont | sigtstp | sigttin | sigttou | sigurg | sigxcpu | sigxfsz | sigvtalrm
  | sigprof | sigwinch | sigio | sigsys

/-- As `Std.Async.Signal.toInt32`. -/
def Signal22.toInt32 : Signal22 → Int32
  | .sighup => 1
  | .sigint => 2
  | .sigquit => 3
  | .sigtrap => 5
  | .sigabrt => 6
  | .sigusr1 => 10
  | .sigusr2 => 12
  | .sigalrm => 14
  | .sigterm => 15
  | .sigchld => 17
  | .sigcont => 18
  | .sigtstp => 20
  | .sigttin => 21
  | .sigttou => 22
  | .sigurg => 23
  | .sigxcpu => 24
  | .sigxfsz => 25
  | .sigvtalrm => 26
  | .sigprof => 27
  | .sigwinch => 28
  | .sigio => 29
  | .sigsys => 31

end OnceCells

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean OnceCells.boolToInt

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean OnceCells.Signal.toInt32

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 1000000 in
certilean OnceCells.Signal22.toInt32

#check @OnceCells.boolToInt.certified.cells
#check @OnceCells.boolToInt.certified.refines
#check @OnceCells.Signal.toInt32.certified.refines
#check @OnceCells.Signal22.toInt32.certified.refines

open Lean
open Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd

namespace CertiLeanTest.Certify.OnceCells

/-- `OnceCells.boolToInt.certified.refines` at the heap object `address c` in the slot of each
closed term `c` of its two reads (`GeneratedValueType.heap`). -/
theorem boolToInt_refines (address : Name → SourceAddress) :
    OnceCallRefines OnceCells.boolToInt.certified.program
      ⟨OnceCells.boolToInt.certified.cells.map fun entry => (entry.1, entry.2.2),
        fun name => .heap (address name)⟩
      OnceCells.boolToInt.certified.function OnceCells.boolToInt.certified.declaration
      OnceCells.boolToInt.certified.code :=
  OnceCells.boolToInt.certified.refines _ fun _ member => by
    simp only [OnceCells.boolToInt.certified.cells, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl <;> exact .heap _ _ rfl

/-- `OnceCells.Signal.toInt32.certified.refines` at the word `word c` in the slot of each closed
term `c` of its three reads, of the IR type `UInt32` of the reads (`GeneratedValueType.scalar`). -/
theorem signal_refines (word : Name → UInt32) :
    OnceCallRefines OnceCells.Signal.toInt32.certified.program
      ⟨OnceCells.Signal.toInt32.certified.cells.map fun entry => (entry.1, entry.2.2),
        fun name => .scalar (.uint32 (word name))⟩
      OnceCells.Signal.toInt32.certified.function OnceCells.Signal.toInt32.certified.declaration
      OnceCells.Signal.toInt32.certified.code :=
  OnceCells.Signal.toInt32.certified.refines _ fun _ member => by
    simp only [OnceCells.Signal.toInt32.certified.cells, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl | rfl <;> exact .scalar _

#assert_axioms boolToInt_refines signal_refines

/-- The validator's node `once i` refuses every read at a module with no once target `i`. -/
example {program : CheckedProgram} {functions : Name → Option Clight.Function}
    {runtime : Runtime.Interface} (module : BodyModule program functions)
    (callee : GeneratedCallee program runtime) {index : Nat} (declaration : LetDecl .impure)
    (missing : module.onces[index]? = none) :
    module.checkOnceRead callee.toJoinedCallee index declaration = false := by
  unfold BodyModule.checkOnceRead BodyModule.checkOnceReadAt
  rw [missing]

/-- The validator's node `once i` refuses a read of a closed term other than that of the target
`i`. -/
example {program : CheckedProgram} {functions : Name → Option Clight.Function}
    {runtime : Runtime.Interface} (module : BodyModule program functions)
    (callee : GeneratedCallee program runtime) {index : Nat} {target : OnceTarget program}
    {declaration : LetDecl .impure} {name : Name} {arguments : Array (Arg .impure)}
    (found : module.onces[index]? = some target) (value : declaration.value = .fap name arguments)
    (other : name ≠ target.name) :
    module.checkOnceRead callee.toJoinedCallee index declaration = false := by
  unfold BodyModule.checkOnceRead BodyModule.checkOnceReadAt
  rw [found, value]
  simp only
  split
  · split
    · simp [other]
    · rfl
  · rfl

end CertiLeanTest.Certify.OnceCells
