/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.WholeModule
public import CertiLean.Tactic.Certify.Imported
public import CertiLean.Tactic.Certify.Verdict.Evaluation

/-!
# The C file of a whole module

A certificate is about the C file that Lean's emitter writes for one function and what it needs. The
C file that Lean writes for a module has all functions of the module. `certilean_module M` elaborates
the source of the imported module `M` again, lowers the C file that Lean writes for it to Clight and
adds the result as an input of the pipeline, `M.module.input`:

* `M.module.record`: the recording of all its compiled declarations, in the order in which Lean writes
  them (`recordModule`);
* `M.module.evaluation`, `evaluation_eq`, `valid`, `checks`: its lowering, which the kernel
  evaluates once for the module (`checkEvaluation`, as for a certificate);
* `M.module.input : Closing.Input`: the C file, `M.module.input.file`;
* `M.module.functions.c`: the function with the C name `c`, with its names as arguments
  (`Closing.Input.FunctionIn`), and `M.module.functions_checked`, the conditions on all these names;
* `M.module.no_local_names`: this C file defines no name of the form of a local variable.

After that `certilean_in_module f` shows for a certificate of a function `f` of `M` that every program
with this file contains the C file of the certificate up to local names, when the program defines no
name of the form of a local variable: `f.certified.in_module`. The kernel compares each function of
the certificate with the one of the module once and computes no renaming.

These theorems are about the C file of the elaborated source. That this is the C file of the build of
`M` is not proved: `recordModule` compares both outside the kernel. The build of `M` has to have the
same compiled declarations and no other ones, also among those that `M` does not export. The C file of
the build has to have the same text. It is the one that Lake wrote (`builtFile?`), or the one that the
command names. Without a C file of the build only what its compiled files store is compared, and the
command says what was not (`notCompared`). The toolchain comes without the C files of its modules.
-/

public meta section

namespace CertiLean.Tactic.Certify.WholeModule

open Lean Meta Elab
open Lean.Compiler.LCNF (getLocalImpureDecls emitC impureSigExt)
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd

/-- The C file of the module `m` in Lake's layout of a build directory `<build>`: `<build>/ir/m.c`, for
the directory `library` = `<build>/lib/lean` of the compiled modules. None when `library` has another
form, as with the options `leanLibDir` and `irDir` of a package. -/
def cFileIn (library : System.FilePath) (m : Name) : Option System.FilePath :=
  match library.components.reverse with
  | "lean" :: "lib" :: build =>
      some (modToFilePath (System.mkFilePath build.reverse / "ir") m "c")
  | _ => none

/-- The C file that Lake's build wrote for the imported module `m`: the one beside the first entry of
the search path that holds `m.olean` (`cFileIn`). None when there is no such file, as for the modules
of the toolchain. -/
def builtFile? (m : Name) : IO (Option System.FilePath) := do
  let some library ← (← searchPathRef.get).findM? fun dir => (modToFilePath dir m "olean").pathExists
    | return none
  let some file := cFileIn library m | return none
  return if ← file.pathExists then some file else none

/-- What `recordModuleFrom` leaves out when it gets no C file of the build. The compiled files of a
module store the names and the code of its declarations, and not these answers of the emitter
(`Imported.answerDifferences`). -/
def notCompared : String :=
  "the order in which the C file of the build has its definitions, which closed terms it lays out as \
    static objects, what the stored code of the compiler leaves out, and the C of `main` and of the \
    function that initializes the module"

/-- The recording of all compiled declarations of the imported module `m`, in the order in which Lean
writes them: what the compiler and the emitter's preparation compute at the end of `m`, elaborated
from the text `input` of its source file `path`.

It fails when the source does not elaborate, when the text of the recording is not the C text that
Lean's emitter writes for the elaborated module (`emitC`), or when `bridgeCheck` fails. It also fails
when the result is not the build of `m`: when a declaration differs in its kernel declaration, its
compiled code or the emitter's answers (as in `Imported.recordImportedFrom`), when the build compiled
a declaration that the source does not have, or when `built?`, the C file of the build, has another
text. Without this file `notCompared` is not compared.

The declarations of the build are those with a stored signature. A module of the module system keeps
the signatures of the declarations that it does not export in its private part. Lean loads this part
for a file that is not of the module system, as every file with this command is. It fails when the part
is not loaded. -/
def recordModuleFrom (m : Name) (path : System.FilePath) (input : String)
    (built? : Option System.FilePath) : CoreM Recording := do
  let env ← getEnv
  let some idx := env.getModuleIdx? m | throwError "certilean_module: {m} is not imported"
  let (some loaded, some data) := (env.header.modules[idx.toNat]?, env.header.moduleData[idx.toNat]?)
    | throwError "certilean_module: no data of {m}"
  if data.isModule && !loaded.importAll then
    throwError "certilean_module: {m} is imported without its private part, so certilean_module cannot \
      read which declarations its build compiled"
  let (inner, messages) ← Imported.elaborate m (env.getModulePackageByIdx? idx) path input
  if messages.hasErrors then throwError "certilean_module: {path} does not elaborate"
  let ((recording, bridge, text), _) ← (withOptions (fun _ => Elab.async.set {} false) do
      let recording ← match ← recordOf m (← getLocalImpureDecls) with
        | .ok recording => pure recording
        | .error message => throwError "certilean_module: {message}"
      if let some reason := Size.longSymbol? recording then throwError "certilean_module: {reason}"
      let text : String ← emitC m
      return (recording, ← bridgeCheck recording, text)).run (← read) { env := inner }
  if let .error message := bridge then
    throwError "certilean_module: the bridge check fails on {path}: {message}"
  unless recording.output.toOption == some text do
    throwError "certilean_module: the recording of {m} has another text than the C file of {m}"
  let names := recording.declarationNames
  if let some n := Imported.difference? (· == ·) names (Imported.kernelDeclaration? inner)
      (Imported.kernelDeclaration? env) then
    throwError "certilean_module: {n} of {path} is not the {n} of {m}"
  if let some n := Imported.codeDifference? names (IR.findEnvDecl inner) (IR.findEnvDecl env) then
    throwError "certilean_module: the compiled code of {n} in {path} differs from the one in {m}"
  let keys := Imported.answerDifferences env idx names recording.environment
  unless keys.isEmpty do
    throwError "certilean_module: the emitter's environment answers of {path} differ from those of \
      {m} at {", ".intercalate keys}"
  let recorded : NameSet := names.foldl (·.insert ·) {}
  let others := ((impureSigExt.getModuleEntries env idx).map (·.name)).filter (!recorded.contains ·)
  unless others.isEmpty do
    throwError "certilean_module: the build of {m} has compiled declarations that {path} does not \
      have: {", ".intercalate ((others.map toString).qsort (· < ·)).toList}"
  if let some built := built? then
    unless recording.output.toOption == some (← IO.FS.readFile built) do
      throwError "certilean_module: the C file {built} of the build of {m} has another text than the \
        one that Lean writes for {path}"
  return recording

/-- `recordModuleFrom` on the source file of the imported module `m`, compared with the C file `given?`
of its build, or without one with the file that Lake wrote (`builtFile?`). Returns the file too. -/
def recordModule (m : Name) (given? : Option System.FilePath := none) :
    CoreM (Recording × Option System.FilePath) := do
  let some path ← Imported.source? m | throwError "certilean_module: no source file of {m}"
  let built? ← match given? with
    | some given => pure (some given)
    | none => builtFile? m
  return (← recordModuleFrom m path (← IO.FS.readFile path) built?, built?)

/-- The namespace of the constants of the C file of the module `m`. -/
def moduleNamespace (m : Name) : Name := m ++ `module

/-- An entry of a C file as terms: its C name, the identifier and the definition. -/
structure Entry where
  name : String
  identifier : Expr
  definition : Expr
  /-- The pair of both. -/
  term : Expr
  /-- The type of such pairs. -/
  type : Expr

/-- The own definitions of the C file with the evaluation `evaluation` (`Closing.Input.ownDefinitions`),
read from the literal of this constant: the string literals, then the lowered definitions. -/
def ownEntries (evaluation : Name) : MetaM (Array Entry) := do
  let literal := (← getConstInfo evaluation).value!
  let unexpected {α : Type} : MetaM α := throwError "unexpected literal {evaluation}"
  unless literal.isAppOfArity ``Evaluation.mk 5 do unexpected
  let lowered := literal.getArg! 3
  unless lowered.isAppOfArity ``ToClight.LoweredTranslationUnit.mk 4 do unexpected
  let (some (type, strings), some (_, definitions)) :=
    ((lowered.getArg! 3).listLit?, (lowered.getArg! 0).listLit?) | unexpected
  (strings ++ definitions).toArray.mapM fun term => do
    let_expr Prod.mk _ _ identifier definition := term | unexpected
    let .app (.const ``LP64ClightContext.sourceIdentifier _) (.lit (.strVal name)) := identifier
      | unexpected
    return { name, identifier, definition, term, type }

/-- The function of a definition with a body. -/
def function? (definition : Expr) : Option Expr :=
  match definition with
  | .app (.const ``Clight.GlobDef.function _) (.app (.const ``Clight.Fundef.internal _) function) =>
      some function
  | _ => none

/-- The term is an identifier: the name of a C source or of a temporary. -/
def isIdentifier (term : Expr) : Bool :=
  term.isAppOfArity ``LP64ClightContext.sourceIdentifier 1 ||
    term.isAppOfArity ``Clight.Positive.bit0 1 || term.isAppOfArity ``Clight.Positive.bit1 1

/-- The term is a C type, whose names a renaming does not move. -/
def isCType (term : Expr) : Bool :=
  match term.getAppFn with
  | .const name _ => (``Clight.CType).isPrefixOf name
  | _ => false

/-- The names of a Clight function that a renaming moves (`Clight.Function.renameLocals`), each once. -/
structure Names where
  /-- The source names that start with `v_`, those of local variables. -/
  locals : Array String := #[]
  /-- The other source names: labels, functions and constants. -/
  others : Array String := #[]
  /-- The temporaries, as terms. -/
  temporaries : Array Expr := #[]
  deriving BEq

/-- The identifier of a source name. -/
def identifierOf (name : String) : Expr :=
  mkApp (mkConst ``LP64ClightContext.sourceIdentifier) (mkStrLit name)

/-- All names as identifiers, in the order of `Closing.Input.FunctionIn`. -/
def Names.all (names : Names) : Array Expr :=
  (names.locals ++ names.others).map identifierOf ++ names.temporaries

/-- The names of the Clight function `function`. The order is that of a traversal which visits equal subterms
once, so functions that differ only in their names give them in the same order. -/
partial def namesOf (function : Expr) : Names :=
  ((visit function).run ({}, {})).2.2
where
  visit (term : Expr) : StateM (Std.HashSet Expr × Names) Unit := do
    if isCType term || (← get).1.contains term then return
    modify fun (seen, names) => (seen.insert term, names)
    match term with
    | .app (.const ``LP64ClightContext.sourceIdentifier _) (.lit (.strVal name)) =>
        modify fun (seen, names) => (seen, if name.startsWith "v_" then
          { names with locals := names.locals.push name }
          else { names with others := names.others.push name })
    | .app (.app (.app (.const ``Clight.Expr.field _) value) _) _ => visit value
    | .app head argument =>
        if isIdentifier term then
          modify fun (seen, names) => (seen, { names with temporaries := names.temporaries.push term })
        else
          visit head
          visit argument
    | _ => return

/-- `fun _ … => body` with `count` identifiers as arguments. -/
def lambdas (count : Nat) (body : Expr) : Expr :=
  count.fold (init := body) fun _ _ body => .lam `name (mkConst ``Clight.Ident) body .default

/-- The function as a function of the names `names` (`namesOf`). -/
partial def abstractNames (function : Expr) (names : Array Expr) : Expr :=
  let index : Std.HashMap Expr Nat := .ofList names.zipIdx.toList
  let rec visit (term : Expr) : Expr := term.replace fun term =>
    if isCType term then some term
    else if isIdentifier term then index[term]?.map fun i => .bvar (names.size - 1 - i)
    else match term with
      | .app (.app (.app (.const ``Clight.Expr.field levels) value) name) type =>
          some (mkApp3 (.const ``Clight.Expr.field levels) (visit value) name type)
      | _ => none
  lambdas names.size (visit function)

/-- The proof that renaming the function `build` of `count` names renames the arguments
(`Clight.Function.Template.renamed`): by definition. -/
def renamedByDefinition (build : Expr) (count : Nat) : Expr :=
  let moved := Array.ofFn (n := count) fun i =>
    mkApp2 (mkConst ``Clight.Renaming.to) (.bvar count) (.bvar (count - 1 - i))
  .lam `other (mkConst ``Clight.Renaming) (lambdas count
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Clight.Function) (mkAppN build moved))) .default

/-- The proof by the kernel that the list `entries` has `entry : type` at the position `position`. -/
def memberAt (type entries entry : Expr) (position : Nat) : Expr :=
  let found := mkApp2 (mkConst ``Option.some [.zero]) type entry
  mkAppN (mkConst ``List.mem_of_getElem? [.zero]) #[type, entries, mkRawNatLit position, entry,
    mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [.zero]) type) found]

/-- The namespace of the functions of the module with the namespace `ns`. -/
def functionName (ns : Name) (name : String) : Name := ns ++ `functions ++ .mkSimple name

/-- The C function `template` at the names `locals`, `others` and `temporaries` as a definition, as in
`Closing.Input.FunctionIn`. -/
def definitionAt (template locals others temporaries : Expr) : MetaM Expr := do
  let identifiers (names : Expr) := mkApp (mkConst ``Closing.Input.sourceNames) names
  let rest ← mkAppM ``HAppend.hAppend #[identifiers others, temporaries]
  let names ← mkAppM ``HAppend.hAppend #[identifiers locals, rest]
  let function := mkApp2 (mkConst ``Clight.Function.Template.apply) template names
  mkAppM ``Clight.GlobDef.function #[mkApp (mkConst ``Clight.Fundef.internal) function]

/-- Adds the functions of the C file `ns.input` with their names as arguments, `ns.functions.c` for the C
name `c` (`Closing.Input.FunctionIn`), and their list `ns.functions` with the check of all names
(`Closing.Input.FunctionsIn.check`). Functions without a local name are left out: they are the same in
every file. Also adds `ns.no_local_names`: this file defines no name of the form of a local variable. It
fails when the module gives a definition such a name, by `@[export]` or `@[extern]`. -/
def addFunctions (ns : Name) : MetaM Unit := do
  let whole := mkConst (ns ++ `input)
  let own := mkApp (mkConst ``Closing.Input.ownDefinitions) whole
  let identifier := mkConst ``Clight.Ident
  let strings (names : Array String) := mkListLit (mkConst ``String) (names.toList.map mkStrLit)
  let entries ← ownEntries (ns ++ `evaluation)
  if let some entry := entries.find? (·.name.startsWith "v_") then
    throwError "the C file defines {entry.name}, a name of the form of a local variable"
  let mut functions := #[]
  for entry in entries, position in [0:entries.size] do
    let some function := function? entry.definition | continue
    let names := namesOf function
    if names.locals.isEmpty then continue
    let all := names.all
    let build := abstractNames function all
    let template := mkApp3 (mkConst ``Clight.Function.Template.mk) (mkRawNatLit all.size) build
      (renamedByDefinition build all.size)
    let (locals, others) := (← strings names.locals, ← strings names.others)
    let temporaries ← mkListLit identifier names.temporaries.toList
    let member := memberAt entry.type own (← mkAppM ``Prod.mk #[entry.identifier,
      ← definitionAt template locals others temporaries]) position
    addDefinition (functionName ns entry.name)
      (mkApp2 (mkConst ``Closing.Input.FunctionIn) whole entry.identifier)
      (mkAppN (mkConst ``Closing.Input.FunctionIn.mk)
        #[whole, entry.identifier, template, locals, others, temporaries, member])
      s!"The C function `{entry.name}` with its names as arguments."
    functions := functions.push (entry.identifier, mkConst (functionName ns entry.name))
  let family := mkApp (mkConst ``Closing.Input.FunctionIn) whole
  let type := mkApp2 (mkConst ``Sigma [.zero, .zero]) identifier family
  let pairs := functions.map fun (name, function) =>
    mkApp4 (mkConst ``Sigma.mk [.zero, .zero]) identifier family name function
  addDefinition (ns ++ `functions) (mkApp (mkConst ``Closing.Input.FunctionsIn) whole)
    (← mkListLit type pairs.toList)
    "The C functions of the module with their names as arguments."
  let true_ ← mkEqRefl (mkConst ``Bool.true)
  discard <| addTheorem (ns ++ `functions_checked)
    (← mkEq (mkApp2 (mkConst ``Closing.Input.FunctionsIn.check) whole (mkConst (ns ++ `functions)))
      (mkConst ``Bool.true)) true_
    "The conditions on the names of the C functions of the module (`Closing.Input.FunctionIn.check`)."
  let names ← strings (entries.map (·.name))
  discard <| addTheorem (ns ++ `no_local_names)
    (mkApp (mkConst ``Closing.Input.NoLocalNames) (mkApp (mkConst ``Closing.Input.whole) whole))
    (mkAppN (mkConst ``Closing.Input.noLocalNames_of_names) #[whole, true_, names,
      ← mkEqRefl (mkApp (mkConst ``Closing.Input.sourceNames) names), true_])
    "The C file of the module defines no name of the form of a local variable."

/-- Adds the C file of the imported module `m` as `M.module.input`, with its recording, its lowering and
the checks. The kernel evaluates the lowering once. Returns the C file of the build with which it is
compared (`recordModule`). -/
def addFile (m : Name) (given? : Option System.FilePath := none) :
    DecisionM (Option System.FilePath) := do
  let ns := moduleNamespace m
  let (recording, built?) ← inPhase "R (record)" (recordModule m given?)
  let (_, recording) ← addRecorded recording (ns ++ `record)
  let compiled := evaluate Config.lp64InlineClosure recording
  if let .error error := compiled then
    reject "K (kernel evaluation)" s!"the lowering of the C file of {m} fails: {repr error}"
  let spent ← IO.mkRef (0, #[])
  let _ ← checkEvaluation spent m ns true compiled
  inPhase "K (kernel evaluation)" do
    let input ← callsInputOf (mkConst (ns ++ `record)) (mkConst (ns ++ `evaluation))
      (mkConst (ns ++ `valid)) (mkConst (ns ++ `checks)) 0 (inline := true)
    addDefinition (ns ++ `input) (← inferType input) input
      s!"The C file that Lean writes for the module `{m}`, elaborated again from its source, as an \
        input of the pipeline. {if built?.isSome then "The C file of the build has the same text."
        else s!"There was no C file of the build to compare it with. Not compared: {notCompared}."}"
  return built?

/-- Adds the C file of the imported module `m` and its functions, with the constants listed at the top
of this file. The result is that of `addFile`. -/
def addModule (m : Name) (given? : Option System.FilePath := none) :
    DecisionM (Option System.FilePath) := do
  let built? ← addFile m given?
  inPhase "K (kernel evaluation)" (addFunctions (moduleNamespace m))
  return built?

/-- What a comparison reads of the C file of a module: the entry at each C name with its position, and the
position of each function in `ns.functions`. -/
structure Index where
  entries : Std.HashMap String (Nat × Entry) := {}
  functions : Std.HashMap String Nat := {}

/-- The index of the C file `ns.input`. -/
def indexOf (ns : Name) : MetaM Index := do
  let mut index : Index := {}
  let env ← getEnv
  let entries ← ownEntries (ns ++ `evaluation)
  for entry in entries, position in [0:entries.size] do
    index := { index with entries := index.entries.insert entry.name (position, entry) }
    if env.contains (functionName ns entry.name) then
      index := { index with functions := index.functions.insert entry.name index.functions.size }
  return index

/-- The proof that the C file `ns.input` of a module, with the index `index`, has the entry `entry` of
another C file. -/
def hasEntry (ns : Name) (index : Index) (entry : Entry) : MetaM Expr := do
  let whole := mkConst (ns ++ `input)
  let own := mkApp (mkConst ``Closing.Input.ownDefinitions) whole
  let some (position, given) := index.entries[entry.name]?
    | throwError "the C file of the module has no {entry.name}"
  let true_ ← mkEqRefl (mkConst ``Bool.true)
  if given.definition == entry.definition then
    return mkAppN (mkConst ``Closing.Input.HasEntry.same) #[whole, entry.term,
      memberAt entry.type own entry.term position]
  if let (some mine, some others, some number) := (function? entry.definition,
      function? given.definition, index.functions[entry.name]?) then
    let (names, inModule) := (namesOf mine, namesOf others)
    if names.locals.size == inModule.locals.size && { names with locals := inModule.locals } == inModule then
      let functions := mkConst (ns ++ `functions)
      let function := mkConst (functionName ns entry.name)
      let family := mkApp (mkConst ``Closing.Input.FunctionIn) whole
      let found ← mkEqRefl (← mkAppM ``Option.some #[mkApp4 (mkConst ``Sigma.mk [.zero, .zero])
        (mkConst ``Clight.Ident) family entry.identifier function])
      let checked := mkAppN (mkConst ``Closing.Input.FunctionsIn.check_at) #[whole, functions,
        mkConst (ns ++ `functions_checked), entry.identifier, function, mkRawNatLit number, found]
      return mkAppN (mkConst ``Closing.Input.FunctionIn.hasEntry) #[whole, entry.identifier, function,
        checked, ← mkListLit (mkConst ``String) (names.locals.toList.map mkStrLit), true_,
        ← mkEqRefl (mkRawNatLit names.locals.size)]
  return mkAppN (mkConst ``Closing.Input.HasEntry.resolved) #[whole, entry.term, given.definition,
    memberAt entry.type own given.term position, true_, ← mkEqRefl (mkConst ``Bool.false)]

/-- Adds `scope.in_module` for the certificate with the input `scope.input` and the module with the
namespace `ns`: every program that contains the C file of the module contains the C file of the
certificate up to local names, when it defines no name of the form of a local variable. -/
def addInModule (ns scope : Name) : MetaM KernelCost := do
  let index ← indexOf ns
  let own ← ownEntries (scope ++ `evaluation)
  let some first := own[0]? | throwError "{scope ++ `input} has no definitions"
  let whole := mkConst (ns ++ `input)
  let part := mkConst (scope ++ `input)
  let mut rest := mkApp (mkConst ``List.nil [.zero]) first.type
  let mut proof := mkApp (mkConst ``Closing.Input.hasEntry_nil) whole
  for entry in own.reverse do
    proof := mkAppN (mkConst ``Closing.Input.hasEntry_cons)
      #[whole, entry.term, rest, ← hasEntry ns index entry, proof]
    rest := mkApp3 (mkConst ``List.cons [.zero]) first.type entry.term rest
  let inline ← mkEqRefl (mkConst ``Bool.true)
  let contained := mkAppN (mkConst ``Closing.Input.containsUpToLocals_of_hasEntry)
    #[whole, part, inline, inline, proof]
  let type ← withLocalDecl `program .implicit (mkConst ``Clight.ProgramInput) fun program => do
    let file (input : Expr) := mkApp (mkConst ``Closing.Input.whole) input
    let contains ← mkAppM ``Clight.ProgramInput.Contains #[program, file whole]
    let result ← mkAppM ``Clight.ProgramInput.ContainsUpToLocals #[program, file part]
    let apart ← mkAppM ``Closing.Input.NoLocalNames #[program]
    mkForallFVars #[program] (← mkArrow contains (← mkArrow apart result))
  addTheorem (scope ++ `in_module) type contained
    s!"Every program that contains the C file which Lean writes for the module (`{ns ++ `input}`) \
      contains the C file of this certificate up to local names, when it defines no name of the form \
      of a local variable."

/-- `certilean_module M` adds the C file that Lean writes for the source of the imported module `M` as
`M.module.input` (`addModule`). It fails when this file and the build of `M` do not pass the
comparisons of `recordModule`, or when the lowering rejects a declaration of `M`.

The C file of the build is the one in Lake's layout of the build directory of `M` (`builtFile?`).
`certilean_module M with_c "FILE"` names it, for a package with another layout. Without a C file of the
build the command says that none was compared, and what that leaves open (`notCompared`). -/
syntax (name := certileanModule) "certilean_module " ident (" with_c " str)? : command

elab_rules : command
  | `(certilean_module $id $[with_c $file]?) => do
    let saved ← getEnv
    match ← Command.liftTermElabM (addModule id.getId (file.map (·.getString))).run with
    | .ok (some _) => pure ()
    | .ok none => logInfo m!"certilean_module: no C file of the build of {id.getId} was compared. The \
        build has the same compiled declarations. Not compared: {notCompared}."
    | .error { phase, reason, .. } => setEnv saved; throwError "certilean_module: {phase}: {reason}"

/-- `certilean_in_module f` adds `in_module` (`addInModule`) beside each certificate of `f` whose claim is
about all programs that contain its C file, under `f.certified` and `f.certified.worlds`. The module of `f`
needs `certilean_module` first. A certificate without closures has the header without `lean_closure_*` and a
claim about its own C file only, and gets nothing. -/
syntax (name := certileanInModule) "certilean_in_module " ident : command

elab_rules : command
  | `(certilean_in_module $id) => Command.liftTermElabM do
    let f ← realizeGlobalConstNoOverloadWithInfo id
    let env ← getEnv
    let some idx := env.getModuleIdxFor? f | throwError "certilean_in_module: {f} is not imported"
    let ns := moduleNamespace env.header.moduleNames[idx.toNat]!
    unless env.contains (ns ++ `input) do
      throwError "certilean_in_module: no {ns ++ `input} (certilean_module adds it)"
    let certified := certileanNamespace env f
    let scopes ← [certified, certified ++ `worlds].filterM fun scope => do
      unless env.contains (scope ++ `input) do return false
      let inline ← whnf (mkApp (mkConst ``Closing.Input.inlineClosure) (mkConst (scope ++ `input)))
      return inline.isConstOf ``Bool.true
    if scopes.isEmpty then
      throwError "certilean_in_module: {f} has no certificate about all programs with its C file"
    for scope in scopes do discard <| addInModule ns scope

end CertiLean.Tactic.Certify.WholeModule
