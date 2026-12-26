import CertiLean
import CertiLeanExamples

/-!
# Statements of the library

`lake env lean scripts/Statements.lean` writes one line per declaration whose name starts with `CertiLean`, sorted by
name, to the file `$STATEMENTS_OUT` (default `statements.tsv`). A private constructor of such a type also has a line. A
line has six fields, separated by tabs:

1. the name, without the prefix of a private one;
2. its kind: `projection` for a structure field, `generated` for a declaration that Lean made for an inductive type;
3. its elaborated type for a reader, pretty-printed on one line with full names, without field notation and without
   `pp.all`, after renaming the universe parameters to `u_1`, `u_2`, ... in their order;
4. a digest of the type that the kernel has;
5. for a definition (not a structure field) whose values are propositions, a digest of its body;
6. for such a definition, the file and the lines of its source.

The printed type hides universe arguments, implicit arguments and each argument that equals its default value. The
digests see them. They leave out what does not change a statement: `mdata`, the names and the binder kinds of bound
variables, and the proofs inside a type, since two proofs of one proposition are equal. A constant counts by its name
when it has a line here or comes from Lean. Every other constant of the library, such as a matcher or a private
definition, counts by its content: nobody else would see that it changed, and Lean numbers the generated names anew when
something before them changes. The body of a definition that is a function or a structure has no digest.

Declarations that Lean generates (recursors, `noConfusion`, `below`, matchers, equation lemmas, `injEq`, the
congruence lemmas `congr_simp` and `congr_eq_<i>`, the functions behind `macro_rules`, internal names) are left out by
their origin. `scripts/statements.py` compares two such files.
-/

open Lean Meta

namespace Statements

/-- The source text declares `name`: Lean stores the place of each such declaration. A declaration that Lean generates
has no place. -/
def written (env : Environment) (name : Name) : Bool :=
  (declRangeExt.find? (level := .server) env name).isSome

/-- `name` is an inductive type. -/
def isType (env : Environment) (name : Name) : Bool :=
  (env.find? name) matches some (.inductInfo _)

/-- Lean gives a function behind a command of the module `module` the name `name` and the type `type`:
`_aux_<module>___<what>_<number>`, where `<what>` is `macroRules_<kind>` for `macro_rules`, `<kind>_<kind>` for
`macro_rules (kind := <kind>)`, `elabRules_<kind>` for `elab_rules` and `unexpand_<constant>` for `notation`. -/
def nameOfCommand (module : Name) (name : String) (type : Name) : Bool :=
  let start := s!"_aux_{"_".intercalate (module.components.map (·.toString (escape := false)))}___"
  let parts := (name.drop start.length).toString.splitOn "_"
  let what := "_".intercalate parts.dropLast
  name.startsWith start && (parts.getLast?.any (·.isNat)) &&
    if what.startsWith "macroRules_" then type == ``Macro
    else if what.startsWith "elabRules_" then
      [``Elab.Command.CommandElab, ``Elab.Term.TermElab, ``Elab.Do.DoElab, ``Elab.Tactic.Tactic].contains type
    else if what.startsWith "unexpand_" then type == ``PrettyPrinter.Unexpander
    else
      let kind := (what.take (what.length / 2)).toString
      kind != "" && what == s!"{kind}_{kind}" && type == ``Macro

/-- `name` is the function behind a `macro_rules`, an `elab_rules` or a `notation`: a definition with the name and the
type that Lean gives such a function (`nameOfCommand`). The source can declare a function with such a name and such a
type by hand, and that one has no line either. It rewrites or elaborates syntax and states nothing. -/
def ofCommand (env : Environment) (name : Name) : Bool :=
  match name, env.getModuleIdxFor? name, env.find? name with
  | .str _ last, some index, some (.defnInfo info) =>
    info.type.constName?.any (nameOfCommand env.header.moduleNames[index]! last)
  | _, _, _ => false

/-- Lean generated `name` for an inductive type, a definition, a command or a proof: it is not a statement of the
library. The environment records this for recursors, `noConfusion` and matchers. A constructor counts as its type does.
A name with a macro scope is that of a macro: Lean does not accept one in the source. The function behind a command has
its own form of name and type (`ofCommand`). For the others the origin is that the source text has no such declaration;
the name then says what Lean generated it for, and this has to exist: `C.injEq` of a constructor `C`, `T.below` of an
inductive type `T`, `f.congr_simp` and the equation lemmas of a constant `f`. Every other declaration of the source is a
statement of the library, whatever its name. -/
partial def generated (env : Environment) (name : Name) : Bool :=
  if let some (.ctorInfo constructor) := env.find? name then generated env constructor.induct
  else isRecCore env name || isAuxRecursor env name || isNoConfusion env name || isMatcherCore env name ||
    name.hasMacroScopes || ofCommand env name ||
    !written env name && (name.isInternalDetail || match name with
      | .str parent s =>
        if s == "injEq" || s == "inj" || s == "sizeOf_spec" then (env.find? parent) matches some (.ctorInfo _)
        else if s == "below" || s == "ctorIdx" || s == "noConfusionType" then isType env parent
        else (s == "congr_simp" || s.startsWith "congr_eq_" || isEqnLikeSuffix s) && env.contains parent
      | _ => false)

/-- Lean generated `name` for an inductive type, and it has a line, as in the dumps of earlier releases:
`T.ctorElimType`, `T.brecOn` of an inductive predicate and the two parts of `T.brecOn`. -/
def generatedForType (env : Environment) (name : Name) : Bool :=
  !written env name && match name with
    | .str (.str type "brecOn") s => (s == "go" || s == "eq") && isType env type
    | .str type s => (s == "brecOn" || s == "ctorElimType") && isType env type
    | _ => false

/-- `name` has a line. A constructor has one when its type has one, also a private constructor: what a type says depends
on all of them. -/
def listed (env : Environment) (name : Name) : Bool :=
  let owner := if let some (.ctorInfo constructor) := env.find? name then constructor.induct else name
  (`CertiLean).isPrefixOf owner && !generated env name

/-- The kind of a declaration, as a word. -/
def kind (env : Environment) (info : ConstantInfo) : String :=
  if generatedForType env info.name then "generated" else match info with
  | .defnInfo _ | .thmInfo _ => if env.isProjectionFn info.name then "projection"
    else if info matches .thmInfo _ then "theorem" else "def"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- `e`, a part of the declaration `info`, with the universe parameters of `info` renamed `u_1`, `u_2`, .... -/
def renamed (info : ConstantInfo) (e : Expr) : Expr :=
  e.instantiateLevelParams info.levelParams <|
    (List.range info.levelParams.length).map fun i => .param (.mkSimple s!"u_{i + 1}")

/-- The type of `info`, on one line. -/
def statement (info : ConstantInfo) : MetaM String := do
  let text ← withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.fieldNotation false
      |>.setBool `pp.all false |>.set `pp.maxSteps (1000000000 : Nat) |>.setBool `pp.deepTerms true) do
    return (← ppExpr (renamed info info.type)).pretty 1000000000
  return " ".intercalate ((text.splitOn "\n").map (·.trimAscii.toString))

/-! ## Digests -/

/-- The module of `name` belongs to the library or its examples. -/
def ofLibrary (env : Environment) (name : Name) : Bool :=
  (env.getModuleIdxFor? name).any fun index =>
    [`CertiLean, `CertiLeanExamples].contains (env.header.moduleNames[index]!).getRoot

/-- The digest of a universe level. Two levels that Lean normalizes to the same one have the same digest. -/
def level (l : Level) : UInt64 :=
  go l.normalize
where
  go : Level → UInt64
    | .zero => 3
    | .succ l => mixHash 5 (go l)
    | .max l r => mixHash (mixHash 7 (go l)) (go r)
    | .imax l r => mixHash (mixHash 11 (go l)) (go r)
    | .param name => mixHash 13 (hash name)
    | .mvar id => mixHash 17 (hash id.name)

/-- The digest of a proof: any two proofs of a proposition are equal. -/
def proof : UInt64 := 19

mutual

/-- The digest of `e`. The state has the digests of the constants and those of the subterms of `e`. The names in `block`
are those of the inductive types whose content is being read, and count by their names. -/
partial def expression (block : List Name) (e : Expr) :
    StateT (Std.HashMap Expr UInt64) (StateT (NameMap UInt64) (ReaderM Environment)) UInt64 := do
  match e with
  | .bvar index => return mixHash 23 index.toUInt64
  | .fvar id => return mixHash 29 (hash id.name)
  | .mvar id => return mixHash 31 (hash id.name)
  | .sort l => return mixHash 37 (level l)
  | .lit (.natVal n) => return mixHash 41 (hash (toString n))
  | .lit (.strVal s) => return mixHash 43 (hash s)
  | .const name levels =>
    return levels.foldl (fun digest l => mixHash digest (level l)) (mixHash 47 (← constant block name))
  | .mdata _ e => expression block e
  | e =>
    if let some digest := (← get)[e]? then return digest
    let digest ← match e with
      | .lam _ type body _ => pure <| mixHash (mixHash 53 (← expression block type)) (← expression block body)
      | .forallE _ type body _ => pure <| mixHash (mixHash 59 (← expression block type)) (← expression block body)
      | .letE _ type value body _ =>
        pure <| mixHash (mixHash (mixHash 61 (← expression block type)) (← expression block value))
          (← expression block body)
      | .proj type index e =>
        pure <| mixHash (mixHash (mixHash 67 (← constant block type)) index.toUInt64) (← expression block e)
      | e => do
        let function := e.getAppFn
        if let .const name _ := function then
          if (← read).find? name matches some (.thmInfo _) then return proof
        let mut digest ← expression block function
        for argument in e.getAppArgs do digest := mixHash (mixHash 71 digest) (← expression block argument)
        pure digest
    modify (·.insert e digest)
    return digest

/-- The digest of the constant `name`: of its name, or of its content when it has no line and is not Lean's. -/
partial def constant (block : List Name) (name : Name) : StateT (NameMap UInt64) (ReaderM Environment) UInt64 := do
  let named := hash (privateToUserName name)
  if block.contains name then return named
  if let some digest := (← get).find? name then return digest
  let env ← read
  let digest ← match env.find? name with
    | none => pure named
    | some info =>
      let of (block : List Name) (info : ConstantInfo) (e : Expr) := (expression block (renamed info e)).run' {}
      if listed env name || !ofLibrary env name then pure named
      else match info with
        | .thmInfo _ => pure proof
        | .defnInfo d => pure <| mixHash (mixHash 73 (← of [] info d.type)) (← of [] info d.value)
        | .ctorInfo c => pure <| mixHash (mixHash 79 (← constant block c.induct)) c.cidx.toUInt64
        | .inductInfo type => do
          let mut digest : UInt64 := 83
          for name in type.all do
            if let some (.inductInfo type) := env.find? name then
              for part in name :: type.ctors do
                if let some info := env.find? part then
                  digest := mixHash (mixHash digest (hash (privateToUserName part))) (← of type.all info info.type)
          pure digest
        | .recInfo _ => pure named
        | info => pure <| mixHash named (← of [] info info.type)
  modify (·.insert name digest)
  return digest

end

/-- The digest of `e`, a part of the declaration `info`, as 16 hexadecimal digits, and the digests of the constants. -/
def digest (env : Environment) (constants : NameMap UInt64) (info : ConstantInfo) (e : Expr) :
    String × NameMap UInt64 :=
  let (digest, constants) := (((expression [] (renamed info e)).run' {}).run constants).run env
  let digits := String.ofList (Nat.toDigits 16 digest.toNat)
  ("".pushn '0' (16 - digits.length) ++ digits, constants)

/-- The values of a definition of type `type` are propositions. -/
def valuesInProp (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type (whnfType := true) fun _ result => return result.isProp

/-- The file and the lines of the declaration `name` of the source. -/
def place (env : Environment) (name : Name) : String :=
  match env.getModuleIdxFor? name, declRangeExt.find? (level := .server) env name with
  | some index, some { range, .. } =>
    let file := "/".intercalate ((env.header.moduleNames[index]!).components.map toString)
    s!"{file}.lean:{range.pos.line}-{range.endPos.line}"
  | _, _ => ""

end Statements

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let path := (← IO.getEnv "STATEMENTS_OUT").getD "statements.tsv"
  let names := env.constants.map₁.fold (init := #[]) fun names name _ =>
    if Statements.listed env name then names.push (toString (privateToUserName name), name) else names
  let names := names.qsort (·.1 < ·.1)
  let handle ← IO.FS.Handle.mk path .write
  let mut constants := {}
  for (text, name) in names do
    let some info := env.find? name | continue
    let printed ← try Statements.statement info catch e => pure s!"<error: {← e.toMessageData.toString}>"
    let (type, seen) := Statements.digest env constants info info.type
    constants := seen
    let mut body := ""
    let mut place := ""
    if let .defnInfo definition := info then
      if !env.isProjectionFn name && (← Statements.valuesInProp info.type) then
        let (value, seen) := Statements.digest env constants info definition.value
        constants := seen
        body := value
        place := Statements.place env name
    handle.putStrLn ("\t".intercalate [text, Statements.kind env info, printed, type, body, place])
  IO.println s!"{names.size} declarations written to {path}"
