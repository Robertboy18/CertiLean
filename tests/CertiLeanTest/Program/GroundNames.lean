/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Ground.SourceCalls
import CertiLean.Tactic.Certify.Ground
import CertiLean.Base.Kernel

/-!
# Programs that define the functions that build a `Name`

`groundNamesCheck` accepts a program that defines a function of `nameOpNames` when the body of the
function is stuck in the closed model (`stuckCode` of `noStepCheck`) or is the chain of
`strOverride` calls of a function of `mkStrNames` (`nameChainCheck`).

* `program` defines `strOverride` and `numOverride` with the bodies that the compiler gives them
  (they compute the hash with `String.hash` and `mixHash`, which have no step in the closed model;
  `numOverride` jumps from one join point to another), `Lean.Name.mkStr2` with the body that the
  compiler gives it, and `two`, which calls `Lean.Name.mkStr2` on `"a"` and `"b"`.
  `groundNamesCheck` holds on it (`program_check`), so every run of the body of `two` returns a
  value that is the name `` `a.b `` in its final heap (`two_source`).
* `groundNamesCheck` rejects `program` with a body of `Lean.Name.mkStr2` that returns its first
  parameter (`wrongChain_check`) and with a body of `strOverride` that returns its first parameter
  (`wrongStr_check`). The ground route's reason (`namesRejection?`) is `none` at `program` and names
  `Lean.Name.mkStr2` at the first of them.
-/

namespace CertiLeanTest.Program.GroundNames

open Lean Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC.ToClight

/-- The parameter `name` of type `type`. -/
def param (name : Name) (type : Expr := ImpureType.object) : Param .impure :=
  { fvarId := ⟨name⟩, binderName := name, type, borrow := false }

/-- `let name : type := value; next`. -/
def bind (name : Name) (type : Expr) (value : LetValue .impure) (next : Code .impure) :
    Code .impure :=
  .let ⟨⟨name⟩, name, type, value⟩ next

/-- The local `name` as an argument. -/
def arg (name : Name) : Arg .impure := .fvar ⟨name⟩

/-- The declaration `name` with the parameters `params` and the body `body`. -/
def decl (name : Name) (params : Array (Param .impure)) (body : Code .impure) : Decl .impure where
  toSignature := { name, levelParams := [], type := ImpureType.object, params }
  value := .code body
  recursive := false
  inlineAttr? := none

/-- The constructor `index` of `name` with `size` fields and 8 scalar bytes, or none. -/
def info (name : Name) (index size ssize : Nat) : CtorInfo :=
  { name, cidx := index, size, usize := 0, ssize }

/-- The compiled body of `Lean.Name.str._override`. -/
def strBody : Code .impure :=
  .jp (.mk ⟨`block_3⟩ `block_3 #[param `x_4 ImpureType.uint64] ImpureType.object
      (bind `x_5 ImpureType.uint64 (.fap ``String.hash #[arg `x_2])
        (bind `x_6 ImpureType.uint64 (.fap ``mixHash #[arg `x_4, arg `x_5])
          (bind `x_7 ImpureType.object
            (.ctor (info `Lean.Name.str._impl 1 2 8) #[arg `x_1, arg `x_2])
            (.sset ⟨`x_7⟩ 2 0 ⟨`x_6⟩ ImpureType.uint64 (.return ⟨`x_7⟩))))))
    (.cases (.mk ``Name ImpureType.object ⟨`x_1⟩ #[
      .ctorAlt (info `Lean.Name.anonymous._impl 0 0 0)
        (bind `x_8 ImpureType.uint64 (.lit (.uint64 1723)) (.jmp ⟨`block_3⟩ #[arg `x_8])),
      .default (bind `x_9 ImpureType.uint64 (.sproj 2 0 ⟨`x_1⟩) (.jmp ⟨`block_3⟩ #[arg `x_9]))]))

/-- The compiled body of `Lean.Name.num._override`. -/
def numBody : Code .impure :=
  .jp (.mk ⟨`block_3⟩ `block_3 #[param `x_4 ImpureType.uint64, param `x_5 ImpureType.uint64]
      ImpureType.object
      (bind `x_6 ImpureType.uint64 (.fap ``mixHash #[arg `x_4, arg `x_5])
        (bind `x_7 ImpureType.object (.ctor (info `Lean.Name.num._impl 2 2 8) #[arg `x_1, arg `x_2])
          (.sset ⟨`x_7⟩ 2 0 ⟨`x_6⟩ ImpureType.uint64 (.return ⟨`x_7⟩)))))
    (.jp (.mk ⟨`block_8⟩ `block_8 #[param `x_9 ImpureType.uint64] ImpureType.object
        (bind `x_10 ImpureType.object (.fap `UInt64.size._closed_0 #[])
          (bind `x_11 ImpureType.uint8 (.fap ``Nat.decLt #[arg `x_2, arg `x_10])
            (.cases (.mk ``Bool ImpureType.object ⟨`x_11⟩ #[
              .ctorAlt (info ``Bool.false 0 0 0)
                (bind `x_12 ImpureType.uint64 (.lit (.uint64 17))
                  (.jmp ⟨`block_3⟩ #[arg `x_9, arg `x_12])),
              .ctorAlt (info ``Bool.true 1 0 0)
                (bind `x_13 ImpureType.uint64 (.fap ``UInt64.ofNatLT #[arg `x_2, .erased])
                  (.jmp ⟨`block_3⟩ #[arg `x_9, arg `x_13]))])))))
      (.cases (.mk ``Name ImpureType.object ⟨`x_1⟩ #[
        .ctorAlt (info `Lean.Name.anonymous._impl 0 0 0)
          (bind `x_14 ImpureType.uint64 (.lit (.uint64 1723)) (.jmp ⟨`block_8⟩ #[arg `x_14])),
        .default
          (bind `x_15 ImpureType.uint64 (.sproj 2 0 ⟨`x_1⟩) (.jmp ⟨`block_8⟩ #[arg `x_15]))])))

/-- The compiled body of `Lean.Name.mkStr2`. -/
def mkStr2Body : Code .impure :=
  bind `x_3 ImpureType.tagged (.ctor (info `Lean.Name.anonymous._impl 0 0 0) #[])
    (bind `x_4 ImpureType.tobject (.fap strOverride #[arg `x_3, arg `x_1])
      (bind `x_5 ImpureType.tobject (.fap strOverride #[arg `x_4, arg `x_2])
        (.return ⟨`x_5⟩)))

/-- The body of `two`: `Lean.Name.mkStr2 "a" "b"`. -/
def twoBody : Code .impure :=
  bind `x_1 ImpureType.object (.lit (.str "a"))
    (bind `x_2 ImpureType.object (.lit (.str "b"))
      (bind `x_3 ImpureType.object (.fap ``Name.mkStr2 #[arg `x_1, arg `x_2])
        (.return ⟨`x_3⟩)))

/-- The program of `strOverride`, `numOverride`, `Lean.Name.mkStr2` with the bodies `strBody`,
`numBody` and `mkStr2` and of `two` with the body `twoBody`. -/
def programWith (strBody mkStr2Body : Code .impure) : List (Decl .impure) :=
  [decl strOverride #[param `x_1, param `x_2] strBody,
    decl numOverride #[param `x_1, param `x_2] numBody,
    decl ``Name.mkStr2 #[param `x_1, param `x_2] mkStr2Body,
    decl `two #[] twoBody]

/-- The program with the compiled bodies. -/
def program : List (Decl .impure) := programWith strBody mkStr2Body

/-- The ground value of the name `` `a.b ``. -/
def twoName : GroundValue := (nameStrs? (.boxed 0) [.string "a", .string "b"]).getD (.boxed 0)

/-- `groundNamesCheck` holds on `program`. -/
theorem program_check : groundNamesCheck program = true := by
  decide +kernel

/-- `groundTable` gives `two` the ground value of `` `a.b ``. -/
theorem two_table : (groundTable program).lookup `two = some twoName := by
  kernel_rfl

/-- In the closed model of `program` over the modeled externs, the `Array` calls and the calls
that build a `Name`, for every `globals`, the declaration of `two` has a body every run of which,
from a state whose heap lies below its next address, returns a value that is the name
`` `a.b `` in its final heap: `groundSource_of_check` with `program_check`. -/
theorem two_source (globals : GlobalInfo) : GroundSource globals program `two twoName :=
  groundSource_of_check program_check two_table globals

/-- `groundNamesCheck` rejects `program` with a body of `Lean.Name.mkStr2` that returns its first
parameter. -/
theorem wrongChain_check : groundNamesCheck (programWith strBody (.return ⟨`x_1⟩)) = false := by
  decide +kernel

/-- `groundNamesCheck` rejects `program` with a body of `strOverride` that returns its first
parameter. -/
theorem wrongStr_check : groundNamesCheck (programWith (.return ⟨`x_1⟩) mkStr2Body) = false := by
  decide +kernel

/- The ground route gives no reason against the names of `program`, and names the body of
`Lean.Name.mkStr2` when it returns its first parameter. -/
#guard (CertiLean.Tactic.Certify.namesRejection? program fun _ => none).isNone
#guard ((CertiLean.Tactic.Certify.namesRejection? (programWith strBody (.return ⟨`x_1⟩))
  fun _ => none).getD "").startsWith "the bodies of [Lean.Name.mkStr2] fail"

end CertiLeanTest.Program.GroundNames
