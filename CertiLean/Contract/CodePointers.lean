/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Callee
public import CertiLean.Simulation.Let.PapLowering

/-!
# The code pointers of a program

A closure of the source heap holds the name of its function, and its block holds a pointer to the C
function. A code map relates the two. The claims on bodies that build or apply closures are for
every code map that gives the functions of the program their own pointers.

* `CodePointers`: a code map gives each function of a function table the pointer to its C function.
* `CodePointers.directContext`: the function table of a module gives that of each of its bodies.
* `codePointerMap`, `codePointers_codePointerMap`: such a map exists for every program and function
  table, with any values at the other names, so the premise of these claims can always be met.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- `CodePointers program context codes`: for every function to which the function table of
`context` gives a C function (`PartialApplicationSourceFunction`), `codes` is the pointer to the
block of its C identifier in the global environment of `program`, when the identifier has one. -/
def CodePointers (program : CheckedProgram) (context : Direct.Context) (codes : Name → Value) :
    Prop :=
  ∀ ⦃functionName : Name⦄ ⦃info : Direct.FunctionInfo⦄
    (source :
      PartialApplicationSourceFunction context LP64ClightContext.context functionName info)
    (block : Block),
    (Global.ofProgram program.input).findSymbol source.identifier = some block →
      codes functionName = .pointer block Offset.zero

/-- The code pointers of the context of a module are those of the context of each of its bodies,
which differs in the current function only (`JoinedCallee.context_eq`). -/
theorem CodePointers.directContext {program : CheckedProgram} {runtime : Runtime.Interface}
    {codes : Name → Value} (callee : JoinedCallee program runtime)
    (pointers : CodePointers program callee.baseContext codes) :
    CodePointers program callee.directContext codes := by
  intro functionName info source block found
  have same :
      Direct.requireFunction callee.baseContext functionName =
        Direct.requireFunction callee.directContext functionName := by
    rw [callee.context_eq]
    rfl
  exact pointers
    { source with requireFunctionEmission := same.trans source.requireFunctionEmission } block found

/-- The code map of the function table of `context` in `program`: the pointer to the C function of
every name that has one in the program, and the value of `other` at every other name. -/
def codePointerMap (program : CheckedProgram) (context : Direct.Context) (other : Name → Value) :
    Name → Value := fun functionName =>
  match Direct.requireFunction context functionName with
  | .ok info =>
      match (LP64ClightContext.context.identifier info.cName).bind
          (Global.ofProgram program.input).findSymbol with
      | some block => .pointer block Offset.zero
      | none => other functionName
  | .error _ => other functionName

/-- **Every program and function table has a code map.** -/
theorem codePointers_codePointerMap (program : CheckedProgram) (context : Direct.Context)
    (other : Name → Value) :
    CodePointers program context (codePointerMap program context other) := by
  intro functionName info source block found
  simp only [codePointerMap, source.requireFunctionEmission, source.identifierResolution,
    Option.bind_some, found]

end CertiLean.CompCert.V318.Concrete.Runtime
