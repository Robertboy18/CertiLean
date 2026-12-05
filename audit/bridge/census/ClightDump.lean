/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.EndToEnd.RocqExport
import LeanCodegen.EmitC.ZeroParameterMain
import LeanCodegen.CompCert.V318.Rocq
import LeanCodegen.Tactic.Codegen.Record
import Lean.Elab.Frontend
import Lean.Elab.Import

/-!
# The emitted Clight of certified functions, as S-expressions

    lake env lean --run audit/bridge/census/ClightDump.lean [--rocq] <Source.lean> <Module> <name>...

elaborates the source file of `<Module>` as `lake exe certify` does (without its controlled
recompilation; in the package `leanCodegen` when the module's root is one of its libraries, so
that the symbol stems are those of the build and `check_bridge` agrees), records each `<name>` (given as in `parseComponents`) with the local
declarations it uses (`recordingFor`, what `record_codegen` records), runs the pipeline on the
recording (`evaluate`, under the configuration of `RocqExport.program?`) and prints, for the
`k`-th name:

* `NAME<TAB>k<TAB>C name<TAB>name<TAB>argument`, the C name (the `@[export]` name if there is one,
  else the stem by `getSymbolStem`: the package prefix `lp_leanCodegen_` for a module of this
  repository's package, as Lake elaborates it; `l_` for the toolchain's), the Lean name and the
  `k`-th argument as given, so that a reader can match the line to its request exactly;
* `FN<TAB>k<TAB>ident<TAB>sexp` for each internal function of the lowered translation unit;
* `EXT<TAB>k<TAB>ident<TAB>kind` for each external function of it;
* `ADDR<TAB>k<TAB>ident<TAB>idents` for each global variable of it whose initializers hold
  addresses (`InitData.addressOf`), with those addresses' identifiers separated by spaces;
* `ERR<TAB>k<TAB>message` when the recording or the evaluation fails;

once, the definitions of the configuration's header as `HDR`, `HEXT` and `HADDR` lines (the
fields of `FN`, `EXT` and `ADDR` with `-` for `k`), and at the end `END<TAB>n` with `n` the number
of names processed (a dump without it is truncated).
With `--rocq` before `<Source.lean>` it prints, instead of the `FN`, `EXT`, `ADDR` and header lines,
for the `k`-th name the `NAME` line and

* `ROCQ<TAB>k<TAB>callee<TAB>program`: `program` is `RocqEncoding.renderProgramInput` (the Rocq
  term of `LeanClight.program_input`, audit/compcert/LeanClightRepresentation.v) of the entry
  program of the function, `zeroParameterProgram input entry e`: `input` is
  `RocqExport.assembled?` of the recording (the program `certify --compcert` exports, before its
  main wrapper), `entry` is `sourceIdentifier "lean_codegen_entry"` and `e` is `entryOf`, the C0
  entry `callEntry` of `certify --bridge` with the call on the zero constants of the function's
  parameter types; `callee` is the function's identifier (its C name, or `_init_<C name>` for a
  constant), in decimal;

or `ERR` when the recording, the assembly or the entry fails (`audit/bridge/census/rocq_check.py`
reads this output).
`audit/bridge/fragment_census.py` reads the output without `--rocq`. The S-expressions keep only what the
fragment booleans of `audit/bridge/rocq/FragmentCheck.v` read (types, operators, the statement
and expression structure, call targets and every variable an expression names). This is
compiled code computing the definitions; nothing here is a proof.
-/

open LeanCodegen.CompCert.V318

namespace FragmentCensus
open Clight

def ident (i : Ident) : String := toString i.toNat

partial def ty : CType → String
  | .void => "(void)"
  | .int size signedness _ =>
      let s := match size with | .i8 => "i8" | .i16 => "i16" | .i32 => "i32" | .ibool => "ibool"
      let g := match signedness with | .signed => "signed" | .unsigned => "unsigned"
      s!"(int {s} {g})"
  | .long signedness _ =>
      s!"(long {match signedness with | .signed => "signed" | .unsigned => "unsigned"})"
  | .float size _ => s!"(float {match size with | .f32 => "f32" | .f64 => "f64"})"
  | .pointer element _ => s!"(ptr {ty element})"
  | .array element length _ => s!"(array {ty element} {length})"
  | .function arguments result _ =>
      s!"(fun ({" ".intercalate (arguments.map ty)}) {ty result})"
  | .struct name _ => s!"(struct {ident name})"
  | .union name _ => s!"(union {ident name})"

def unop : UnaryOperation → String
  | .notBool => "notbool" | .notInt => "notint" | .neg => "neg" | .absFloat => "absfloat"

def binop : BinaryOperation → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .mod => "mod"
  | .and => "and" | .or => "or" | .xor => "xor" | .shiftLeft => "shl" | .shiftRight => "shr"
  | .equal => "eq" | .notEqual => "ne" | .less => "lt" | .greater => "gt"
  | .lessEqual => "le" | .greaterEqual => "ge"

partial def expr : Expr → String
  | .constInt _ t => s!"(cint {ty t})"
  | .constFloat _ t => s!"(cfloat {ty t})"
  | .constSingle _ t => s!"(csingle {ty t})"
  | .constLong _ t => s!"(clong {ty t})"
  | .variable n t => s!"(var {ident n} {ty t})"
  | .tempVariable n t => s!"(temp {ident n} {ty t})"
  | .dereference p t => s!"(deref {expr p} {ty t})"
  | .addressOf v t => s!"(addrof {expr v} {ty t})"
  | .unary op v t => s!"(unop {unop op} {expr v} {ty t})"
  | .binary op l r t => s!"(binop {binop op} {expr l} {expr r} {ty t})"
  | .cast v t => s!"(cast {expr v} {ty t})"
  | .field v _ t => s!"(field {expr v} {ty t})"
  | .sizeOf m t => s!"(sizeof {ty m} {ty t})"
  | .alignOf m t => s!"(alignof {ty m} {ty t})"

def external : ExternalFunction → String
  | .external name _ => s!"external:{name}" | .builtin name _ => s!"builtin:{name}"
  | .runtime name _ => s!"runtime:{name}" | .volatileLoad _ => "volatileLoad"
  | .volatileStore _ => "volatileStore" | .malloc => "malloc" | .free => "free"
  | .memcpy _ _ => "memcpy" | .annotation .. => "annotation"
  | .annotationValue .. => "annotationValue" | .inlineAssembly .. => "inlineAssembly"
  | .debug .. => "debug"

mutual
partial def stmt : Statement → String
  | .skip => "(skip)"
  | .assign l r => s!"(assign {expr l} {expr r})"
  | .setTemp _ v => s!"(set {expr v})"
  | .call _ f args => s!"(call {expr f} ({" ".intercalate (args.map expr)}))"
  | .builtin _ ef _ args => s!"(builtin {external ef} ({" ".intercalate (args.map expr)}))"
  | .sequence a b => s!"(seq {stmt a} {stmt b})"
  | .ifThenElse c a b => s!"(if {expr c} {stmt a} {stmt b})"
  | .loop a b => s!"(loop {stmt a} {stmt b})"
  | .break => "(break)"
  | .continue => "(continue)"
  | .return none => "(return)"
  | .return (some e) => s!"(return {expr e})"
  | .switch d cases => s!"(switch {expr d} ({cases_ cases}))"
  | .label _ b => s!"(label {stmt b})"
  | .goto _ => "(goto)"
partial def cases_ : LabeledStatements → String
  | .nil => ""
  | .cons _ b tail => s!"{stmt b} {cases_ tail}"
end

def function (f : Function) : String :=
  s!"(function {ty f.returnType} {stmt f.body})"

def functions (definitions : List (Clight.Ident × GlobDef)) : List (String × String) :=
  definitions.filterMap fun
    | (i, .function (.internal f)) => some (ident i, function f)
    | _ => none

/-- The external functions of a translation unit, with the kind of each. -/
def externals (definitions : List (Clight.Ident × GlobDef)) : List (String × String) :=
  definitions.filterMap fun
    | (i, .function (.external ef ..)) => some (ident i, external ef)
    | _ => none

/-- The global variables whose initializers hold addresses, with those addresses' identifiers. -/
def addresses (definitions : List (Clight.Ident × GlobDef)) : List (String × String) :=
  definitions.filterMap fun
    | (i, .variable v) =>
      match v.initializers.filterMap fun | .addressOf n _ => some (ident n) | _ => none with
      | [] => none
      | targets => some (ident i, " ".intercalate targets)
    | _ => none

/-- The lines of one translation unit: `FN`, `EXT` and `ADDR` (`HDR`, `HEXT` and `HADDR` for the
header) with the field `k`. -/
def unitLines (header : Bool) (k : String) (definitions : List (Clight.Ident × GlobDef)) :
    List String :=
  let tag (kind : String) := if header then "H" ++ kind else kind
  (functions definitions).map (fun (i, s) => s!"{if header then "HDR" else "FN"}\t{k}\t{i}\t{s}") ++
  (externals definitions).map (fun (i, s) => s!"{tag "EXT"}\t{k}\t{i}\t{s}") ++
  (addresses definitions).map (fun (i, s) => s!"{tag "ADDR"}\t{k}\t{i}\t{s}")

def clean (s : String) : String := s.replace "\n" " " |>.replace "\t" " "

/-- The name of an argument: its components separated by the character U+001F, each `s:text`
(a string component) or `n:digits` (a numeric one), as `nameComponents` of the corpus reports. -/
def parseComponents (text : String) : Lean.Name :=
  (text.splitOn "\x1f").foldl (init := .anonymous) fun name part =>
    if part.startsWith "n:" then .num name ((part.drop 2).toString.toNat!)
    else .str name (part.drop 2).toString

/-- The constant of the C type `t` with all bits zero (at a pointer type the null pointer, a long
constant as for `lean_box(0)`); `none` at a type that has no constant. -/
def zeroOf : CType → Option Expr
  | t@(.int ..) => some (.constInt 0 t)
  | t@(.long ..) => some (.constLong 0 t)
  | t@(.float .f64 _) => some (.constFloat 0 t)
  | t@(.float .f32 _) => some (.constSingle 0 t)
  | t@(.pointer ..) => some (.constLong 0 t)
  | _ => none

/-- The entry of `function` at `callee`: `callEntry callee temp function []` (the C0 wrapper
`int lean_codegen_entry(void) { temp = callee(…); return temp; }` of `certify --bridge`) with the
call on the constants `zeroOf` of the parameter types; `none` when a parameter type has none. At
scalar parameters these are `scalarConstant` of zero scalars, as `callEntry` makes them. -/
def entryOf (callee temp : Ident) (function : Function) : Option Function := do
  let arguments ← function.parameters.mapM fun (_, t) => zeroOf t
  let entry := LeanCodegen.EmitC.EntryPointClight.callEntry callee temp function []
  match entry.body with
  | .sequence (.sequence .skip (.call result target [])) rest =>
      some { entry with body := .sequence (.sequence .skip (.call result target arguments)) rest }
  | _ => none

/-- The `ROCQ` line of the `k`-th name (C name `cName`) of a recording whose assembled program is
`input`, or the reason it has none. -/
def rocqLine (k cName : String) (input : ProgramInput) : Except String String := do
  let source := LeanCodegen.EmitC.LP64ClightContext.sourceIdentifier
  let found := [cName, "_init_" ++ cName].findSome? fun n =>
    match input.definitions.lookup (source n) with
    | some (.function (.internal f)) => some (source n, f)
    | _ => none
  let some (callee, f) := found | throw s!"no internal function {cName} in the assembled program"
  let some e := entryOf callee (LeanCodegen.EmitC.LP64ClightContext.freshIdentifier 0) f
    | throw "a parameter type has no constant"
  let program := LeanCodegen.EmitC.EntryPointClight.zeroParameterProgram input
    (source "lean_codegen_entry") e
  return s!"ROCQ\t{k}\t{ident callee}\t{LeanCodegen.CompCert.V318.RocqEncoding.renderProgramInput program}"

/-- The roots of the libraries of the package `leanCodegen` (lakefile.lean). -/
def packageRoots : List Lean.Name := [`LeanCodegen, `LeanCodegenTest, `LeanCodegenCertify]

end FragmentCensus

open Lean Elab
open LeanCodegen.EndToEnd
open LeanCodegen.Tactic.Codegen

open FragmentCensus in
def main (args : List String) : IO UInt32 := do
  let (rocq, args) := match args with | "--rocq" :: rest => (true, rest) | _ => (false, args)
  let path :: moduleText :: names := args
    | IO.eprintln "usage: ClightDump.lean [--rocq] <Source.lean> <Module> <name>..."; return 2
  let module := moduleText.toName
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let input ← IO.FS.readFile path
  let options := Elab.async.set {} false
  let inputCtx := Parser.mkInputContext input path
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let header : HeaderSyntax := header
  let package? := if packageRoots.contains module.getRoot then some "leanCodegen" else none
  let (env, messages) ← processHeaderCore header.startPos header.imports header.isModule
    options messages inputCtx (mainModule := module) (package? := package?) (headerStx? := header)
  let state ← IO.processCommands inputCtx parserState (Command.mkState env messages options)
  if state.commandState.messages.hasErrors then
    IO.eprintln s!"ClightDump: {module} does not elaborate"
    for m in state.commandState.messages.toList do
      if m.severity == .error then IO.eprintln s!"  {← m.toString}"
    return 2
  let moduleEnv := state.commandState.env
  let coreContext : Core.Context :=
    { fileName := path, fileMap := inputCtx.fileMap, options, maxHeartbeats := 0 }
  let mut headerDone := false
  let mut index := 0
  for text in names do
    index := index + 1
    let name := parseComponents text
    let result ← (((recordingFor #[name]).run coreContext { env := moduleEnv }).toBaseIO)
    match result with
    | .error e => IO.println s!"ERR\t{index}\trecord: {clean (← e.toMessageData.toString)}"
    | .ok (recording, _) =>
      let cfg := RocqExport.config ((RocqExport.importedInitializers? recording).getD [])
      if rocq then
        let cName := ((getExportNameFor? moduleEnv name).map (·.toString)).getD
          (getSymbolStem moduleEnv name)
        IO.println s!"NAME\t{index}\t{cName}\t{name}\t{text}"
        match RocqExport.assembled? cfg recording with
        | none => IO.println s!"ERR\t{index}\tassembled? is none"
        | some input =>
          match rocqLine (toString index) cName input with
          | .ok line => IO.println line
          | .error reason => IO.println s!"ERR\t{index}\t{reason}"
        continue
      unless headerDone do
        match cfg.header with
        | .ok h =>
          for line in unitLines true "-" h.definitions do IO.println line
          headerDone := true
        | .error _ => IO.println s!"ERR\t-\theader"
      match evaluate cfg recording with
      | .error _ => IO.println s!"ERR\t{index}\tevaluate"
      | .ok evaluation =>
        IO.println s!"NAME\t{index}\t{((getExportNameFor? moduleEnv name).map (·.toString)).getD (getSymbolStem moduleEnv name)}\t{name}\t{text}"
        for line in unitLines false (toString index) evaluation.lowered.definitions do
          IO.println line
  IO.println s!"END\t{index}"
  return 0
