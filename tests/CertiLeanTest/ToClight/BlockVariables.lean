/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.CompCert.V318.Concrete.Laws
import CertiLean.EndToEnd.Evaluation
import CertiLean.Tactic.Certify.Record
import CertiLean.Base.Kernel

/-!
# The automatic variables of blocks that declare one name

`ToClight.addDeclaredLocal` lists a declared automatic variable by `ToClight.addVariable`, which
adds no second entry of one identifier and type. A name is declared again only after the block
of its earlier declaration ended (`ToClight.addLocal` rejects a declaration of a bound name), so
the two declarations share the variable.

* `entryReady definition arity`, a Boolean check of the lowering of `definition`, gives a lowered
  function with a function entry (`ClightSemantics.FunctionEntry1`) in the concrete CompCert 3.18
  model from every memory with every `arity` arguments (`functionEntry1_of_entryReady`, for
  every definition that passes the check).
* `tailBlocks` has the shape of Lean 4.35's two self tail calls (`emitTailCall`): each branch is a
  block that declares `_tmp_0` and `_tmp_1` and then jumps to `_start`. Its lowering lists
  `_tmp_0` and `_tmp_1` once each (`tailBlocks_variables`, by the kernel), and it passes
  `entryReady` (`tailBlocks_entryReady`, by the kernel), so it has a function entry
  (`tailBlocks_functionEntry1`). One example.
* `distinctBlocks` declares `a` and `b` in two blocks: its variables are `a` and `b` in the order
  of the text, the list that the lowering gave before variables were shared, since
  `ToClight.addVariable` adds a variable it does not list in front
  (`ToClight.addVariable_of_not_mem`). One example.
* `typedBlocks` declares `_tmp_0` at `uint8_t` and at `uint32_t` in two blocks: no variable is
  shared, its lowering lists the identifier twice (`typedBlocks_variables`) and it fails
  `entryReady` (`typedBlocks_not_entryReady`), as before. One example.
* `swapTwice`: the lowered function of its recording (compiled code, `evaluate`) has distinct
  parameter and variable names, the three `_tmp_i` once each, while its C text declares `_tmp_0` in
  two blocks. One example.
-/

namespace CertiLeanTest.ToClight.BlockVariables

open CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Indexed lookup gives the same first result under collisions and shadowing. -/
example {α : Type} (key : α → Nat) (depth n : Nat) (xs : List α) :
    ToClight.lookupNumber key depth n xs = xs.find? (fun x => n == key x) :=
  ToClight.lookupNumber_eq key depth n xs

/-- A fresh scope needs no information about the key. -/
example (n : Nat) : ToClight.lookupNumber id 4 n [] = none := rfl

/-- Equal bucket positions leave the first entry for each complete key. -/
example : ToClight.lookupNumber Prod.fst 5 1 [(65522, 3), (1, 2), (1, 4)] =
    some (1, 2) := rfl

/-- A collision alone does not make an identifier present. -/
example : ToClight.lookupNumber id 5 1 [65522] = none := rfl

/-- A trailing zero is part of the name. -/
example : ToClight.byteNumber [97] ≠ ToClight.byteNumber [97, 0] := by
  rw [Ne, ToClight.byteNumber_inj]
  decide

/-- Whether `definition` lowers in the LP64 context to a function whose parameters and variables
have distinct names and whose `arity` parameters have integer types. -/
def entryReady (definition : Surface.FunctionDefinition) (arity : Nat) : Bool :=
  match ToClight.lowerFunction LP64ClightContext.context definition with
  | .ok lowered =>
      decide (((lowered.function.parameters ++ lowered.function.variables).map Prod.fst).Nodup) &&
        lowered.function.parameters.all (fun parameter =>
          match parameter.2 with
          | .int .. => true
          | _ => false) &&
        lowered.function.parameters.length == arity
  | .error _ => false

/-- A definition that passes `entryReady` lowers to a function that has a function entry in the
concrete CompCert 3.18 model from every memory with every `arity` arguments. -/
theorem functionEntry1_of_entryReady {definition : Surface.FunctionDefinition} {arity : Nat}
    (ready : entryReady definition arity = true) :
    ∃ lowered, ToClight.lowerFunction LP64ClightContext.context definition = .ok lowered ∧
      ∀ (program : CheckedProgram) (runtime : Runtime.Interface) (memory : Memory.State)
        (arguments : List Value), arguments.length = arity →
        ∃ locals temps entryMemory,
          ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime)
            lowered.function arguments memory locals temps entryMemory := by
  unfold entryReady at ready
  split at ready
  · rename_i lowered lowering
    refine ⟨lowered, lowering, fun program runtime memory arguments length => ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at ready
    obtain ⟨⟨nodup, integers⟩, arity_eq⟩ := ready
    refine Laws.functionEntry_nonempty program runtime lowered.function arguments memory nodup
      (fun parameter member => ?_) (by rw [arity_eq, length])
    have integer := integers parameter member
    obtain ⟨_, type⟩ := parameter
    cases type <;> first | exact .int _ _ _ | cases integer
  · cases ready

/-- `uint8_t` in C. -/
def u8 : Surface.CType := .uint8

/-- A read of the `uint8_t` local `name`. -/
def read (name : String) : Surface.Expr := .local name u8

/-- `uint8_t name = value;` -/
def declare (name value : String) : Surface.Statement :=
  .declare .automatic u8 name (some (.expression (read value)))

/-- `l = r;` at `uint8_t`. -/
def assign (l r : String) : Surface.Statement := .assign (read l) (read r)

/-- `uint8_t tailBlocks(uint8_t x, uint8_t y, uint8_t n)`: at `_start`, return `x` when `n` is
zero; otherwise the first branch passes `(y, x)` and the second `(x, y)` to the next iteration,
each in a block that declares `_tmp_0` and `_tmp_1`, the shape of Lean 4.35's self tail call. -/
def tailBlocks : Surface.FunctionDefinition where
  linkage := .internal
  result := u8
  name := "tailBlocks"
  parameters := [⟨u8, some "x"⟩, ⟨u8, some "y"⟩, ⟨u8, some "n"⟩]
  body := [.label "_start" [
    .ifThenElse .code (read "n")
      (.ifThenElse .code (read "x")
        (.block [declare "_tmp_0" "y", declare "_tmp_1" "x", assign "x" "_tmp_0",
          assign "y" "_tmp_1", .goto "_start"])
        (.block [declare "_tmp_0" "x", declare "_tmp_1" "y", assign "x" "_tmp_0",
          assign "y" "_tmp_1", .goto "_start"]))
      (.return (some (read "x")))]]

/-- The identifiers and types of the variables of the lowering of `definition` in the LP64
context, `none` when it does not lower. -/
def loweredVariables (definition : Surface.FunctionDefinition) :
    Option (List (Clight.Ident × Clight.CType)) :=
  match ToClight.lowerFunction LP64ClightContext.context definition with
  | .ok lowered => some lowered.function.variables
  | .error _ => none

/-- The Clight `uint8_t` of the LP64 context. -/
def clightU8 : Clight.CType := .int .i8 .unsigned Clight.noAttr

/-- The two blocks of `tailBlocks` share `_tmp_0` and `_tmp_1`. -/
theorem tailBlocks_variables :
    loweredVariables tailBlocks = some [
      (LP64ClightContext.sourceIdentifier "_tmp_0", clightU8),
      (LP64ClightContext.sourceIdentifier "_tmp_1", clightU8)] := by
  kernel_rfl

/-- `tailBlocks` passes `entryReady` with its three parameters. -/
theorem tailBlocks_entryReady : entryReady tailBlocks 3 = true := by
  decide +kernel

/-- `tailBlocks` lowers to a function that has a function entry from every memory with every
three arguments. -/
theorem tailBlocks_functionEntry1 :
    ∃ lowered, ToClight.lowerFunction LP64ClightContext.context tailBlocks = .ok lowered ∧
      ∀ (program : CheckedProgram) (runtime : Runtime.Interface) (memory : Memory.State)
        (arguments : List Value), arguments.length = 3 →
        ∃ locals temps entryMemory,
          ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime)
            lowered.function arguments memory locals temps entryMemory :=
  functionEntry1_of_entryReady tailBlocks_entryReady

/-- `uint8_t distinctBlocks(uint8_t x)`: two blocks that declare `a` and `b`. -/
def distinctBlocks : Surface.FunctionDefinition where
  linkage := .internal
  result := u8
  name := "distinctBlocks"
  parameters := [⟨u8, some "x"⟩]
  body := [.block [declare "a" "x", assign "x" "a"], .block [declare "b" "x", assign "x" "b"],
    .return (some (read "x"))]

/-- The variables of `distinctBlocks` are `a` and `b`, in the order of the text. -/
theorem distinctBlocks_variables :
    loweredVariables distinctBlocks = some [
      (LP64ClightContext.sourceIdentifier "a", clightU8),
      (LP64ClightContext.sourceIdentifier "b", clightU8)] := by
  kernel_rfl

/-- `uint8_t typedBlocks(uint8_t x, uint32_t y)`: two blocks that declare `_tmp_0` at `uint8_t`
and at `uint32_t`. -/
def typedBlocks : Surface.FunctionDefinition where
  linkage := .internal
  result := u8
  name := "typedBlocks"
  parameters := [⟨u8, some "x"⟩, ⟨.uint32, some "y"⟩]
  body := [.block [declare "_tmp_0" "x", assign "x" "_tmp_0"],
    .block [.declare .automatic .uint32 "_tmp_0" (some (.expression (.local "y" .uint32))),
      .assign (.local "y" .uint32) (.local "_tmp_0" .uint32)],
    .return (some (read "x"))]

/-- The two declarations of `_tmp_0` at two types give two variables of one identifier. -/
theorem typedBlocks_variables :
    loweredVariables typedBlocks = some [
      (LP64ClightContext.sourceIdentifier "_tmp_0", clightU8),
      (LP64ClightContext.sourceIdentifier "_tmp_0", .int .i32 .unsigned Clight.noAttr)] := by
  kernel_rfl

/-- So `typedBlocks` fails `entryReady`: its variable names are not distinct. -/
theorem typedBlocks_not_entryReady : entryReady typedBlocks 2 = false := by
  decide +kernel

/-- Two self tail calls in two branches, each of which Lean 4.35 emits as a block that declares
`_tmp_0`, `_tmp_1` and `_tmp_2`. -/
def swapTwice (x y : UInt8) : Nat → UInt8
  | 0 => x
  | n + 1 => if n % 2 == 0 then swapTwice y x n else swapTwice (y + 1) x n

certilean_record swapTwice

/-- The C text and the lowered function of `swapTwice` in the evaluation of its recording. -/
def swapTwiceLowered : Option (String × Clight.Function) :=
  match evaluate (Config.lp64With false) swapTwice.certified.record with
  | .ok evaluation =>
      (evaluation.definitions.find? (·.definition.name.endsWith "swapTwice")).map fun d =>
        (evaluation.unit.render, d.lowered.function)
  | .error _ => none

-- the C text declares `_tmp_0` in two blocks
#guard (swapTwiceLowered.map fun (text, _) => (text.splitOn " _tmp_0 = ").length) == some 3

#guard (swapTwiceLowered.map fun (_, function) =>
  let names := (function.parameters ++ function.variables).map Prod.fst
  names.eraseDups.length == names.length &&
    ["_tmp_0", "_tmp_1", "_tmp_2"].all fun name =>
      names.count (LP64ClightContext.sourceIdentifier name) == 1) == some true

end CertiLeanTest.ToClight.BlockVariables
