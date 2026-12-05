/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Verdict

/-!
# Phase V: the certificates a module states

When a module already has constants named like the certificates that the
certification of a declaration `f` adds, the executable `certify` validates
them instead of trusting their names: `checkCertificate` accepts each only when
it is the constant `certifyRecorded` generates afresh under its name
(`sameConstant`, up to the sharing of the sections, `sharedAgrees`), every
constant it depends on agrees with the generated environment
(`constantDisagreement`), and its axioms are within `propext`,
`Classical.choice` and `Quot.sound`. `originDisagreement` is the one comparison of a constant of
the module, and the constants it depends on, with the constant of the same name in the generated
environment, which the executable also applies to the definition of a function and its
dependencies before it copies them there; `importedFrom?` and `sameCopy` are its parts.
-/

namespace LeanCodegen.Tactic.Codegen

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open LeanCodegen.EndToEnd
open LeanCodegen.Tactic


/-! ## Certificates the module states -/

/-- The module a constant of `env` is imported from, or `none` for a constant of its own module. -/
def importedFrom? (env : Environment) (name : Name) : Option Name :=
  (env.getModuleIdxFor? name).bind fun index => env.header.moduleNames[index.toNat]?

/--
Whether the constants `left` and `right` have the same kind, universe
parameters and type and, for definitions, the same value and safety. Theorems
are compared by their statements.
-/
def sameConstant (left right : ConstantInfo) : Bool :=
  left.levelParams == right.levelParams && left.type == right.type &&
    match left, right with
    | .defnInfo left, .defnInfo right => left.value == right.value && left.safety == right.safety
    | .thmInfo _, .thmInfo _ => true
    | _, _ => false

/--
Whether `left`, a constant of the module, and `right`, a constant of the same name in the
certifying environment, are the same declaration: the same kind, universe parameters and
type, and the same value and safety for a definition or an opaque constant, the same
parameters, indices and constructors for an inductive type, and the same inductive type and
index for a constructor. Theorems are compared by their statements, and recursors, which the
kernel generates with their inductive type, by their types. Types and values are compared by
`same`, equality unless given.
-/
def sameCopy (left right : ConstantInfo) (same : Expr → Expr → Bool := (· == ·)) : Bool :=
  left.levelParams == right.levelParams && same left.type right.type &&
    match left, right with
    | .defnInfo left, .defnInfo right => same left.value right.value && left.safety == right.safety
    | .thmInfo _, .thmInfo _ => true
    | .opaqueInfo left, .opaqueInfo right =>
        same left.value right.value && left.isUnsafe == right.isUnsafe
    | .inductInfo left, .inductInfo right =>
        left.numParams == right.numParams && left.numIndices == right.numIndices &&
          left.ctors == right.ctors && left.all == right.all && left.isUnsafe == right.isUnsafe
    | .ctorInfo left, .ctorInfo right =>
        left.induct == right.induct && left.cidx == right.cidx &&
          left.numParams == right.numParams && left.numFields == right.numFields
    | .recInfo left, .recInfo right => left.all == right.all
    | _, _ => false

/-- Whether `name` is a theorem of `env`. -/
def isTheorem (env : Environment) (name : Name) : Bool :=
  match env.find? name with
  | some (.thmInfo _) => true
  | _ => false

/--
Whether `left`, an expression of `leftEnv`, and `right`, an expression of `rightEnv`, are the same
up to the names of the constants they mention: where one has a constant of `leftEnv`, the other
may have a constant of `rightEnv` with the same universe levels and another name when both are
theorems, whatever their statements, or both are definitions that are the same declaration
(`sameCopy`) up to the same renaming, `fuel` levels deep. Anything else, such as a literal or a
constant of the same name, at any depth, is compared by `==`.

The premise is that `left` and `right` are at the same place of two terms that the kernel checked,
each in its own environment: a declaration of the module, which `replayClosure` checks again before
a function is certified, and the constant of the certifying environment, imported from a module
that Lean built. At a place where both have a theorem, everything around it is the same up to this
renaming, so the type that the place requires is definitionally the same proposition on both
sides (a theorem, applied or projected, is a proof of a proposition), and the kernel identifies any
two proofs of a proposition (proof irrelevance): the statements of the two theorems need not be
compared. Two definitions of different names that are the same declaration up to the renaming have
definitionally the same value. Two elaborations of a declaration `d` name such auxiliary constants
differently: its proofs `d._proof_1` and `d._proof_3`, and its matchers `d.match_2` and
`d.match_3`. A definition that differs from Lean's in a literal under an application is not the
same.
-/
partial def sameUpToRenaming (leftEnv rightEnv : Environment) (fuel : Nat := 4) :
    Expr → Expr → Bool
  | .const left levels, .const right levels' =>
      levels == levels' && (left == right || isTheorem leftEnv left && isTheorem rightEnv right ||
        match fuel, leftEnv.find? left, rightEnv.find? right with
        | fuel + 1, some (.defnInfo leftInfo), some (.defnInfo rightInfo) =>
            sameCopy (.defnInfo leftInfo) (.defnInfo rightInfo)
              (sameUpToRenaming leftEnv rightEnv fuel)
        | _, _, _ => false)
  | .app f a, .app g b =>
      sameUpToRenaming leftEnv rightEnv fuel f g && sameUpToRenaming leftEnv rightEnv fuel a b
  | .lam _ t x i, .lam _ u y j | .forallE _ t x i, .forallE _ u y j =>
      i == j && sameUpToRenaming leftEnv rightEnv fuel t u &&
        sameUpToRenaming leftEnv rightEnv fuel x y
  | .letE _ t v x nondep, .letE _ u w y nondep' =>
      nondep == nondep' && sameUpToRenaming leftEnv rightEnv fuel t u &&
        sameUpToRenaming leftEnv rightEnv fuel v w && sameUpToRenaming leftEnv rightEnv fuel x y
  | .mdata _ x, .mdata _ y => sameUpToRenaming leftEnv rightEnv fuel x y
  | .proj s i x, .proj t j y => s == t && i == j && sameUpToRenaming leftEnv rightEnv fuel x y
  | left, right => left == right

/--
Whether the constants `pending` of the module of `moduleEnv`, and the constants of the module
they depend on, are the constants of those names of `generated`, the environment where certify
proves the certificates: the first that is not, with why, or the constants checked so far, those
of `visited` among them. A constant `name` with `inCertificates name`, one that `generated`
produces as a certificate, must be the same constant in both (`sameConstant`), and the constants of
its statement and, for a definition, of its value are then checked in turn. Any other constant
agrees when
* both environments import it from the same module, or
* neither imports it (a constant of the module that `generated` holds a copy of,
  `missingDependencies` in the executable), or `generated` imports it from the module of
  `moduleEnv` itself (a module of Init or Std, which `Tactic.Codegen.Certify` imports), and the
  two are the same declaration up to the names of the theorems and definitions they mention
  (`sameCopy` by `sameUpToRenaming`), whose constants other than theorems, which stand for
  proofs only, are then checked in turn (those of the statement alone for a theorem); the
  definitions of `generated` that stand for definitions of the module under other names are not
  checked, since their values are those of the module's, which are; or
* neither imports it and `generated` lacks it: no constant of `generated` names it (one of
  another name stands for it, as `d.match_3` for `d.match_2`), and its constants are checked in
  turn.

A constant of the module that `generated` imports from another module (a homonym), one that the
module imports and `generated` lacks and one that the two import from different modules
disagree.
-/
partial def originDisagreement (moduleEnv generated : Environment) (inCertificates : Name → Bool) :
    List Name → NameSet → Except (Name × String) NameSet
  | [], visited => pure visited
  | name :: pending, visited => do
      if visited.contains name then
        return ← originDisagreement moduleEnv generated inCertificates pending visited
      let visited := visited.insert name
      -- The constants `info` depends on, then `pending`.
      let next (info : ConstantInfo) (certificate : Bool) : Except (Name × String) NameSet :=
        let used := match info with
          | .thmInfo _ => info.type.getUsedConstants.filter (!isTheorem moduleEnv ·)
          | _ => if certificate then info.type.getUsedConstants ++
                ((info.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
              else info.getUsedConstantsAsSet.toArray.filter (!isTheorem moduleEnv ·)
        originDisagreement moduleEnv generated inCertificates (used.toList ++ pending) visited
      if inCertificates name then
        let some info := moduleEnv.find? name
          | throw (name, s!"{name} is not a constant of the module")
        let some expected := generated.find? name
          | throw (name, s!"{name} is not a constant the closing theorem produces")
        unless sameConstant info expected do
          throw (name, s!"{name} differs from the constant the closing theorem produces")
        return ← next info true
      -- The same declaration, of the module in `moduleEnv`, in `generated` a copy or the
      -- constant `generated` imports from the module itself.
      let sameDeclaration (place : String) : Except (Name × String) NameSet := do
        let some info := moduleEnv.find? name
          | throw (name, s!"{name} is not a constant of the module")
        -- No constant of `generated` names it: a definition of `generated` under another name
        -- stands for it (`sameUpToRenaming`).
        let some expected := generated.find? name | next info false
        unless sameCopy info expected (sameUpToRenaming moduleEnv generated) do
          throw (name, s!"{name} differs from {place} in the certifying environment")
        next info false
      match importedFrom? moduleEnv name, importedFrom? generated name with
      | some module, some expected =>
          if module == expected then
            originDisagreement moduleEnv generated inCertificates pending visited
          else throw (name, s!"{name} is imported from {module}, not from {expected}")
      | none, none => sameDeclaration "its copy"
      | none, some expected =>
          if expected == moduleEnv.header.mainModule then
            sameDeclaration s!"the constant imported from {expected}"
          else throw (name, s!"{name} is a constant of the module, not imported from {expected}")
      | some _, none =>
          throw (name, s!"{name} is not a constant of the certifying environment")

/--
V: the first constant among `pending`, and the constants under `ns` they mention, on which the
current environment, that of the module, and `generated` disagree, with why
(`originDisagreement`, where the constants under `ns` are the certificates). `visited` holds the
constants checked so far.
-/
def constantDisagreement (generated : Environment) (ns : Name) (pending : List Name)
    (visited : NameSet) : CoreM (Option String) := do
  return match originDisagreement (← getEnv) generated (ns.isPrefixOf ·) pending visited with
    | .ok _ => none
    | .error (_, reason) => some reason

/--
What a constant generated under the suffix `suffix` of `f.codegen` states, as the validation
messages print it.
-/
def certificateText : Name → String
  | `refines => "the refinement"
  | `returns => "the return value"
  | `total => "the total correctness"
  | `computes => "the computation"
  | suffix => s!"the generated statement `{suffix}`"

/-- `e` with every sections constant of `env` (`isSectionsName`) replaced by its value. -/
def unfoldSections (env : Environment) (e : Expr) : Expr :=
  e.replace fun
    | .const name [] =>
        if isSectionsName name then
          match env.find? name with
          | some (.defnInfo definition) => some definition.value
          | _ => none
        else none
    | _ => none

/--
V: whether `info`, the constant `f.codegen.suffix` of the current module for `suffix` among
`sections`, `sections_eq` and `sections_render`, agrees with `generated`, where `sectionsEq`
is `f.codegen.sections_eq` of `generated` and `ns` is `f.codegen`. Certification shares one
constant `g.codegen.sections`, and its rendering theorem `g.codegen.sections_render`, among
the functions of a module whose evaluations have the same sections, named after the first
function certified, so which function owns them depends on the order of certification. These
constants are therefore compared with every sections constant replaced by its value
(`unfoldSections`): `f.codegen.sections` must be a definition holding the sections of `f`'s
evaluation, `f.codegen.sections_eq` must state the generated equation, and
`f.codegen.sections_render` must state that those sections render to the initialization text
of `f.codegen.record`.
-/
def sharedAgrees (env generated : Environment) (ns suffix : Name)
    (info sectionsEq : ConstantInfo) : Bool :=
  info.levelParams.isEmpty && !info.isUnsafe &&
    match sectionsEq.type.eq? with
    | none => false
    | some (_, _, generatedSections) =>
      let sections := unfoldSections generated generatedSections
      match suffix, info with
      | `sections, .defnInfo definition =>
          definition.safety == .safe &&
            definition.type == mkConst ``EmitC.Clight.GeneratedSections &&
            definition.value == sections
      | `sections_eq, .thmInfo _ =>
          unfoldSections env info.type == unfoldSections generated sectionsEq.type
      | `sections_render, .thmInfo _ =>
          match info.type.eq? with
          | some (type, lhs, rhs) =>
              type == mkConst ``String &&
                unfoldSections env lhs ==
                  mkApp (mkConst ``EmitC.Clight.GeneratedSections.render) sections &&
                rhs == mkApp (mkConst ``Recording.initializationText) (mkConst (ns ++ `record))
          | none => false
      | _, _ => false

/--
Whether the private constant `name`, named like a certificate of `f` (`certificateOwner?`), is
named as the certification of `f` itself names its constants: `f` is private and `name` has `f`'s
private prefix (`_private.<module>.0`), so `name` is `f.codegen.s` (the certificates of a private
function are named after its private constant). A private name of a public `f`, or one under
another private prefix, is not (`audit/bridge/certify/tests/private/BridgePrivateForged.lean`
tests both). Macro scopes are erased first
(`Name.append` puts the suffix before them).
-/
def ownPrivate (f name : Name) : Bool :=
  match privatePrefix? f.eraseMacroScopes, privatePrefix? name.eraseMacroScopes with
  | some own, some other => own == other
  | _, _ => false

/--
V: whether the constants `existing` of the current module, named like constants that the
certification of `f` adds (`certificateOwner?`, possibly private; any suffix), certify `f`.
`verdict` is the decision of `certifyRecorded` in `generated` on the recording
of `f` that `recordDeclaration f` computes and `bridgeRecorded` checks in the
current environment. When it is a rejection, so is the result. Otherwise each
of `existing` must be public or a private name of `f`'s own (`ownPrivate`: `f` is private and the
constant has `f`'s private prefix; every other private name rejects), `generated`
must have a constant of the same name (a
theorem named like a certificate that the certification of `f` does not produce, such as
`f.codegen.total` for a function without one, rejects), and the two must be the same
constant (`sameConstant`: a theorem states the generated statement, a definition has the
generated value), except that the constants of the sections that certification shares among
the functions of a module are compared up to the sharing (`sharedAgrees`); every constant
its statement and, for a definition, its value depend on, other than sections constants,
must agree with `generated` (`constantDisagreement`), and its axioms must lie within
`propext`, `Classical.choice` and `Quot.sound`. The result is `verdict` with the axioms of
`existing` added.
-/
def checkCertificate (f : Name) (existing : Array Name) (generated : Environment)
    (verdict : Verdict) : DecisionM Certified := do
  let ns := f ++ `codegen
  let phase := "V (validation)"
  let names := ", ".intercalate (existing.toList.map fun name => toString (privateToUserName name))
  let certified ← match verdict with
    | .certified certified => pure certified
    | .rejected rejection =>
        reject phase s!"{names} {if existing.size == 1 then "is named like a certificate"
            else "are named like certificates"} of {f}, but certify generates no certificate \
          of {f}: {rejection.phase}: {rejection.reason}"
  let env ← getEnv
  let mut axioms := certified.axioms
  for name in existing do
    let user := privateToUserName name
    if isPrivateName name && !ownPrivate f name then
      reject phase s!"{user} exists but is private"
    let some info := env.find? name | reject phase s!"{user} is not a constant of the module"
    let suffix := certificateSuffix ns name
    let shared := suffix == `sections || suffix == `sections_eq || suffix == `sections_render
    let some expected := generated.find? (if shared then ns ++ `sections_eq else name)
      | reject phase s!"{user} is named like a certificate of {f}, but certify does not \
          generate it"
    let isTheorem := if shared then suffix != `sections else expected matches .thmInfo _
    let what := if isTheorem then s!"does not state {certificateText suffix} of {f}'s recording"
      else s!"is not the definition certify generates for {f}'s recording"
    unless if shared then sharedAgrees env generated ns suffix info expected
        else sameConstant info expected do
      reject phase s!"{user} exists but {what}"
    let used := (match info with
      | .thmInfo _ => info.type.getUsedConstants
      | _ => info.type.getUsedConstants ++
          ((info.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]).filter
      (!isSectionsName ·)
    if let some reason ← inPhase phase (constantDisagreement generated ns used.toList {}) then
      reject phase s!"{user} exists but {what}: {reason}"
    let found ← inPhase phase (collectAxioms name)
    let outside := found.filter (!Axioms.defaultAllowed.contains ·)
    unless outside.isEmpty do
      reject phase s!"{user} depends on axiom {", ".intercalate (outside.toList.map toString)}, \
        outside {Axioms.defaultAllowed}"
    for axiomName in found do
      unless axioms.contains axiomName do axioms := axioms.push axiomName
  return { certified with axioms }

end LeanCodegen.Tactic.Codegen
