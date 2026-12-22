/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Linked

/-!
# A linked constant is static only when its module makes it static

Lean marks a constant as a static value (`isSimpleGroundDecl`) only when the constants it reads
were compiled before it in the same environment, and no module stores that mark. So
`Lean.Parser.Tactic.Conv.ext`, which reads `Lean.binderIdent` of `Init.Notation`, is a once cell
in `Init.Conv` that `initialize_Init_Conv` sets: the C file of that module declares
`lean_object* l_Lean_Parser_Tactic_Conv_ext`, not a `const` static object.

`readsExt` reads `Lean.Parser.Tactic.Conv.ext` in a closed term, and `readsBoth` reads
`Lean.binderIdent` too. For both, the linker compiles `Conv.ext` into the file and it is not a
static value there either: it compiles first only the constants of the module of `Conv.ext`
(`uncompiledConstants`), and it does not link a constant that would be a static value reading one
of another module (`foreignGround?`). `certilean readsExt with_imports` proves the single-stage
claim `refines_published` over that file and beside it the chain `refines_published_chain`, whose
stages assign `Conv.ext` and what it reads before `readsExt` is published.

`missingHelper?` names a helper only when every node of a publication order that calls a helper
which the evaluation does not define calls the same one.
-/

namespace CertiLean.Tactic.LinkedStaticTests

open Lean CertiLean.Tactic.Certify.Once

/-- For each of `names`: whether linking the callees of `root` with their closed terms links it,
and whether it is then a simple ground value. The links are removed afterwards. -/
def linkedStatic (root : Name) (names : Array Name) : CoreM (Array (Name × Bool × Bool)) := do
  let (linked, _) ← Decide.linkCallees root (closedTerms := true)
  let env ← getEnv
  let declarations := linked.foldl (· ++ ·.declarations) #[]
  Decide.unlinkCallees linked
  return names.map fun n => (n, declarations.contains n, Compiler.LCNF.isSimpleGroundDecl env n)

/-- A syntax node around the syntax of the conv tactic `ext`. -/
def readsExt : ParserDescr :=
  ParserDescr.node `readsExt 1022 Lean.Parser.Tactic.Conv.ext

/-- A syntax node that reads the syntax of the conv tactic `ext` and then `Lean.binderIdent`. -/
def readsBoth : ParserDescr :=
  ParserDescr.node `readsBoth 1022
    (ParserDescr.binary `andthen Lean.Parser.Tactic.Conv.ext Lean.binderIdent)

/-- info: #[(`Lean.Parser.Tactic.Conv.ext, true, false)] -/
#guard_msgs in
#eval linkedStatic ``readsExt #[``Lean.Parser.Tactic.Conv.ext]

/-- info: #[(`Lean.Parser.Tactic.Conv.ext, true, false)] -/
#guard_msgs in
#eval linkedStatic ``readsBoth #[``Lean.Parser.Tactic.Conv.ext]

#guard_msgs (drop warning, drop info) in
certilean readsExt with_imports

/-- info: (true, true) -/
#guard_msgs in
#eval show CoreM (Bool × Bool) from do
  let env ← getEnv
  return (env.contains `CertiLean.Tactic.LinkedStaticTests.readsExt.certified.refines_published,
    env.contains `CertiLean.Tactic.LinkedStaticTests.readsExt.certified.refines_published_chain)

#guard_msgs in
#guard missingHelper? [⟨0, `a, #[], [], [], none, .helper `f none⟩, ⟨1, `b, #[], [], [], none, .helper `f none⟩] ==
  some `f

#guard_msgs in
#guard missingHelper? [⟨0, `a, #[], [], [], none, .helper `f none⟩, ⟨1, `b, #[], [], [], none, .helper `g none⟩] ==
  none

end CertiLean.Tactic.LinkedStaticTests
