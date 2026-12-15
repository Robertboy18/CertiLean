/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Decide

/-!
# The name builders of `Init.Prelude` pass the names check of the ground route

The functions of `ToClight.nameOpNames` (`Lean.Name.str._override`, `Lean.Name.num._override` and
`Lean.Name.mkStr1` to `mkStr8`) and the node kinds of `Init.Prelude` (its definitions of type
`SyntaxNodeKind`, such as `Lean.charLitKind`) are compiled here from the mono-phase declarations
that their module stores, with the passes after `saveMono` and without closed-term extraction
(`compileStored`, as `Tactic.Decide.linkCallee` compiles a function of another module). On the
impure declarations that this gives:

* each function of `ToClight.nameOpNames` passes `ToClight.nameBodyCheck`, and
  `ToClight.groundNamesCheck` holds;
* `ToClight.groundTable` gives each of the fourteen node kinds the value `ToClight.nameStr?` of
  the anonymous name and the string of the kind, and the hash word of that value is `Name.hash`
  of the name;
* the body of `mkStr2` given to `mkStr3` fails `ToClight.nameBodyCheck`.

These are checks of the compiled code of the toolchain, not proofs: they pin that the theorem
`ToClight.groundSource_of_check` applies to the recordings of these declarations.
-/

namespace CertiLeanTest.Program.GroundNamesPrelude

open Lean Lean.Compiler.LCNF
open CertiLean.EmitC

/-- The impure declarations that the passes after `saveMono` compute from the mono-phase
declaration of `g` that its module stores, without closed-term extraction. -/
def compileStored (g : Name) : CoreM (Array (Decl .impure)) := do
  let some stored := getDeclCore? (← getEnv) monoExt g
    | throwError m!"no stored mono-phase declaration of {g}"
  let passes ← match CertiLean.Tactic.Decide.passesAfterMono (← getPassManager) with
    | .ok passes => pure passes
    | .error reason => throwError m!"{reason}"
  withOptions (compiler.extract_closed.set · false) do
  CompilerM.run (phase := .mono) do
    CertiLean.Tactic.Decide.runPasses passes #[← stored.internalize]

/-- The node kinds of `Init.Prelude`, each with the string of its name `Name.mkStr1 text`. -/
def preludeKinds : CoreM (List (Name × String)) := do
  let env ← getEnv
  let some prelude := env.getModuleIdx? `Init.Prelude
    | throwError m!"no module Init.Prelude"
  let kinds := env.constants.map₁.fold (init := #[]) fun kinds name info =>
    match info, env.getModuleIdxFor? name with
    | .defnInfo definition, some module =>
        if module == prelude && definition.type == .const ``SyntaxNodeKind [] then
          match definition.value with
          | .app (.const ``Name.mkStr1 []) (.lit (.strVal text)) => kinds.push (name, text)
          | _ => kinds.push (name, "")
        else kinds
    | _, _ => kinds
  return kinds.toList

/-- The compiled declarations of `names`, each name once. -/
def compiled (names : List Name) : CoreM (List (Decl .impure)) := do
  let mut declarations : Array (Decl .impure) := #[]
  for g in names do
    for declaration in ← compileStored g do
      unless declarations.any (·.name == declaration.name) do
        declarations := declarations.push declaration
  return declarations.toList

/-- The declaration of `P` named `name` and its body. -/
def bodyOf? (P : List (Decl .impure)) (name : Name) : Option (Decl .impure × Code .impure) :=
  P.findSome? fun declaration =>
    match declaration.value with
    | .code body => if declaration.name == name then some (declaration, body) else none
    | .extern _ => none

/--
info: [true, true, true, true, true, true, true, true, true, true]
groundNamesCheck true
14 kinds: [true, true, true, true, true, true, true, true, true, true, true, true, true, true]
mkStr3 with the body of mkStr2 false
-/
#guard_msgs in
#eval show CoreM Unit from withoutModifyingEnv do
  let kinds ← preludeKinds
  let P ← compiled (ToClight.nameOpNames ++ kinds.map (·.1))
  IO.println (ToClight.nameOpNames.map fun name => match bodyOf? P name with
    | some (declaration, body) => ToClight.nameBodyCheck P declaration body
    | none => false)
  IO.println s!"groundNamesCheck {ToClight.groundNamesCheck P}"
  let table := ToClight.groundTable P
  let agrees := kinds.map fun (kind, text) =>
    match table.lookup kind, ToClight.nameStr? (.boxed 0) text with
    | some value@(.constructor 1 _ [word]), some expected =>
        text != "" && reprStr value == reprStr expected && word == (Name.mkStr1 text).hash.toNat
    | _, _ => false
  IO.println s!"{kinds.length} kinds: {agrees}"
  let wrong := match bodyOf? P ``Name.mkStr3, bodyOf? P ``Name.mkStr2 with
    | some (mkStr3, _), some (_, body) => ToClight.nameBodyCheck P mkStr3 body
    | _, _ => true
  IO.println s!"mkStr3 with the body of mkStr2 {wrong}"

end CertiLeanTest.Program.GroundNamesPrelude
