/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.RenameLocals
public import CertiLean.CompCert.V318.LinkOrder
public import CertiLean.EndToEnd.Config
public import CertiLean.Program.ModuleInitializer
public import CertiLean.Source.Claim.AllTables

/-!
# Programs that contain a C file

`program.Contains file`: the C file `file` is linked into the program `program`
(`Clight.ProgramInput.LinksInto`), and no other file of the program defines a runtime function that
`file` declares (`runtime`). The other files may define the Lean functions and constants that `file`
only declares, as the C files of a Lean program do. The program may also have another body for the
function that initializes the module, because the C file of the whole module initializes more constants
than a file with a part of it. This function is known by its form
`lean_object* f(uint8_t builtin)` alone (`Program.isModuleInitializer`): every function of the file
with this form may have another body in the program. No function of a declaration has it
(`Program.isModuleInitializer_eq_false`). A theorem about a function of `file` is proved once for every
program that contains it (`Closing.Input`). That the program has an initial memory is not part of the
relation, and the theorems take it as a premise of its own.

* `runtimeSymbols`: the C names of the runtime functions that a claim uses besides those of the
  header, whose behavior is a contract of the external call.
* `IsRuntime entry`: the entry of a C file is a definition of its header or names one of these
  functions.
* `Kept entry`: the entry is neither a declaration nor the initializer of a module, or it is one of a
  runtime function. A program that contains a file has every such entry of the file
  (`ProgramInput.Contains.mem`), and nothing else at its name (`ProgramInput.Contains.eq_of_mem`).
* `ProgramInput.Contains.refl`: a program with distinct names contains itself.
  `ProgramInput.Contains.trans`: containment is transitive.
* `ProgramInput.ContainsUpToLocals`: **the program contains the file up to the names of parameters,
  local variables, temporaries and labels**. Lean numbers these over all functions of a C file, so
  the C file of a whole module has other local names than a file with a part of the module, and a
  program can contain both only in this sense. The program has every function of the file, except one
  of the form of a module initializer, with other local names
  (`ProgramInput.ContainsUpToLocals.function_mem`), and such a function has the same calls
  (`Concrete/RenameLocals.lean`).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- C functions of the Lean runtime with a contract that a generated file declares itself: the scalar
test, the slow paths of the arithmetic, the comparisons and the conversions of numbers, and the
boxed readers. -/
def contractSymbols : List String :=
  ["lean_is_scalar", "lean_unbox", "lean_box", "lean_inc", "lean_dec", "lean_dec_ref_cold",
    "lean_nat_big_eq", "lean_nat_big_lt", "lean_nat_big_le", "lean_int_big_eq", "lean_int_big_lt",
    "lean_int_big_le", "lean_int_big_nonneg", "lean_nat_big_add", "lean_nat_big_sub",
    "lean_nat_big_mul", "lean_nat_overflow_mul", "lean_nat_big_div", "lean_nat_big_div_exact",
    "lean_nat_big_mod", "lean_nat_big_land", "lean_nat_big_lor", "lean_nat_big_xor",
    "lean_nat_big_shiftr", "lean_int_big_neg", "lean_int_big_add", "lean_int_big_sub",
    "lean_int_big_mul", "lean_int_big_div", "lean_int_big_div_exact", "lean_int_big_mod",
    "lean_int_big_ediv", "lean_int_big_emod", "lean_big_int_to_nat", "lean_big_size_t_to_int",
    "lean_big_int64_to_int", "lean_big_usize_to_nat", "lean_big_uint64_to_nat",
    "lean_uint8_of_big_nat", "lean_uint16_of_big_nat", "lean_uint32_of_big_nat",
    "lean_uint64_of_big_nat", "lean_usize_of_big_nat", "lean_int8_of_big_int",
    "lean_int16_of_big_int", "lean_int32_of_big_int", "lean_int64_of_big_int",
    "lean_isize_of_big_int"]

/-- The C names of the runtime functions that a claim may use besides those of the header:
`contractSymbols` and the operations of the tables of standard externs. -/
def runtimeSymbols : List String :=
  contractSymbols ++ CertiLean.Runtime.Primitives.tableSymbols

/-- **A runtime function of a C file**: a definition of one of the two headers of
`Config.lp64WithFacts`, or an entry at the identifier or with the external name of a function of
`runtimeSymbols`. -/
inductive IsRuntime (entry : Clight.Ident × Clight.GlobDef) : Prop
  | header (inlineClosure : Bool)
      (member : entry ∈ (Config.lp64WithFacts inlineClosure).header.definitions)
  | identifier {symbol : String} (listed : symbol ∈ runtimeSymbols)
      (named : LP64ClightContext.context.identifier symbol = some entry.1)
  | external {symbol : String} {signature : Clight.Signature} {arguments : List Clight.CType}
      {result : Clight.CType} {convention : Clight.CallingConvention}
      (listed : symbol ∈ runtimeSymbols)
      (declared :
        entry.2 = .function (.external (.external symbol signature) arguments result convention))

/-- **What a program that contains a C file keeps of it**: the entries that are neither declarations
nor the initializer of a module, and the runtime functions. -/
def Kept (entry : Clight.Ident × Clight.GlobDef) : Prop :=
  entry.2.isKept = true ∨ IsRuntime entry

/-- An internal function that initializes no module is kept. -/
theorem Kept.internal {identifier : Clight.Ident} {function : Clight.Function}
    (ordinary : Program.isModuleInitializer function = false) :
    Kept (identifier, .function (.internal function)) :=
  .inl (Clight.GlobDef.isFinal_internal ordinary)

/-- An entry at the C name of an operation of the tables is kept. -/
theorem Kept.table {symbol : String} (listed : symbol ∈ CertiLean.Runtime.Primitives.tableSymbols)
    {identifier : Clight.Ident} {definition : Clight.GlobDef}
    (named : LP64ClightContext.context.identifier symbol = some identifier) :
    Kept (identifier, definition) :=
  .inr (.identifier (List.mem_append_right _ listed) named)

/-- No function of `contractSymbols` has a name that CompCert reserves (`malloc`, `free` or a
builtin), so its declaration is an `EF_external` of its name. -/
theorem externalFunction_contractSymbols {symbol : String} (listed : symbol ∈ contractSymbols)
    (signature : Clight.Signature) :
    ToClight.externalFunction LP64ClightContext.context symbol signature =
      .external symbol signature := by
  have ordinary : (contractSymbols.all fun name =>
      decide (Utf8.bytes name ≠ ToClight.mallocBytes) &&
        decide (Utf8.bytes name ≠ ToClight.freeBytes) &&
          decide ((Utf8.bytes name).take ToClight.builtinPrefixBytes.length ≠
            ToClight.builtinPrefixBytes)) = true := by
    decide +kernel
  have checked := List.all_eq_true.mp ordinary _ listed
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨malloc, free⟩, builtin⟩ := checked
  unfold ToClight.externalFunction
  simp only [malloc, free, builtin, ite_false, decide_false, Bool.false_and, Bool.false_eq_true]

/-- The declaration of an external function of `contractSymbols` is kept. -/
theorem Kept.contract {identifier : Clight.Ident} {symbol : String} {signature : Clight.Signature}
    {arguments : List Clight.CType} {result : Clight.CType}
    {convention : Clight.CallingConvention} (listed : symbol ∈ contractSymbols) :
    Kept (identifier,
      .function (.external (.external symbol signature) arguments result convention)) :=
  .inr (.external (List.mem_append_left _ listed) rfl)

/-- The declaration that lowering gives a function of `contractSymbols` is kept. -/
theorem Kept.named {identifier : Clight.Ident} {symbol : String} {signature : Clight.Signature}
    {arguments : List Clight.CType} {result : Clight.CType}
    {convention : Clight.CallingConvention} (listed : symbol ∈ contractSymbols) :
    Kept (identifier, .function (.external
      (ToClight.externalFunction LP64ClightContext.context symbol signature) arguments result
      convention)) :=
  externalFunction_contractSymbols listed signature ▸ .contract listed

/-- `kept_definition` proves that a program keeps a definition that is given up to its parameters:
the definition is neither a declaration nor the initializer of a module, or it declares a function of
`contractSymbols`. -/
macro "kept_definition" : tactic => `(tactic| first
  | exact .inl rfl
  | exact .contract (by decide)
  | exact .named (by decide))

end CertiLean.EndToEnd

namespace CertiLean.CompCert.V318.Clight

open CertiLean.EmitC.Program (isModuleInitializer)
open CertiLean.EndToEnd (IsRuntime Kept)

/-- **The program `program` contains the C file `file`**: the file is linked into it
(`ProgramInput.LinksInto`), where the program may have another body for the initializer of the module,
that is for each function of the form `lean_object* f(uint8_t builtin)`
(`Program.isModuleInitializer`), and the program has the file's own entry of each runtime function
(`runtime`). A program in which another file gives a body to a runtime function that the header of the
file declares, `lean_dec` for example, does not contain it. -/
structure ProgramInput.Contains (program file : ProgramInput) : Prop
    extends file.LinksInto program isModuleInitializer where
  runtime : ∀ entry ∈ file.definitions, IsRuntime entry → entry ∈ program.definitions

namespace ProgramInput.Contains

/-- A program with distinct definition names contains itself. -/
theorem refl {program : ProgramInput} (nodup : (program.definitions.map Prod.fst).Nodup) :
    program.Contains program :=
  ⟨.refl nodup, fun _ member _ => member⟩

/-- A program that contains a program contains all that it contains. -/
theorem trans {first second third : ProgramInput} (outer : first.Contains second)
    (inner : second.Contains third) : first.Contains third :=
  ⟨inner.toLinksInto.trans outer.toLinksInto, fun _ member runtime =>
    outer.runtime _ (inner.runtime _ member runtime) runtime⟩

/-- **A program has every kept entry of a file that it contains.** -/
theorem mem {program file : ProgramInput} (contains : program.Contains file)
    {entry : Ident × GlobDef} (member : entry ∈ file.definitions) (kept : Kept entry) :
    entry ∈ program.definitions :=
  kept.elim (contains.mem_of_isFinal member) (contains.runtime entry member)

/-- **What a program has at the name of a kept entry of a file that it contains is this entry.** -/
theorem eq_of_mem {program file : ProgramInput} (contains : program.Contains file)
    {name : Ident} {definition other : GlobDef} (member : (name, definition) ∈ program.definitions)
    (inner : (name, other) ∈ file.definitions) (kept : Kept (name, other)) : definition = other :=
  contains.toLinksInto.eq_of_mem member (contains.mem inner kept)

end ProgramInput.Contains

/-- **The program `program` contains the C file `file` up to the names of local variables**: with the
parameters, local variables, temporaries and labels of its functions renamed, one renaming for each
function (`ProgramInput.renameLocals`), it contains the file (`ProgramInput.Contains`). So a function
of the form `lean_object* f(uint8_t builtin)` may have another body in the program. The renamings
leave the names of the definitions of the program alone (`Renaming.Fixes`), because a body names a
global function or variable in the same way as a local one. -/
def ProgramInput.ContainsUpToLocals (program file : ProgramInput) : Prop :=
  ∃ renamings : Ident → Renaming, (∀ name, (renamings name).Fixes program) ∧
    (program.renameLocals renamings).Contains file

/-- A program that contains a file contains it up to local names. -/
theorem ProgramInput.Contains.upToLocals {program file : ProgramInput}
    (contains : program.Contains file) : program.ContainsUpToLocals file :=
  ⟨fun _ => .refl, fun _ => .refl _, by rwa [ProgramInput.renameLocals_refl]⟩

/-- The renaming leaves the name `builtin` alone. By this name of its parameter one knows a function
that initializes a module (`Program.isModuleInitializer`). -/
def Renaming.FixesBuiltin (names : Renaming) : Prop :=
  names.to (EmitC.LP64ClightContext.sourceIdentifier "builtin") =
    EmitC.LP64ClightContext.sourceIdentifier "builtin"

/-- The inverse of a renaming leaves the name `builtin` alone when the renaming does. -/
theorem Renaming.FixesBuiltin.symm {names : Renaming} (fixes : names.FixesBuiltin) :
    names.symm.FixesBuiltin := by
  show names.of _ = _
  conv => lhs; rw [← fixes]
  exact names.of_to _

/-- A renamed function initializes a module exactly when the function does. -/
theorem Function.isModuleInitializer_renameLocals {names : Renaming} (fixes : names.FixesBuiltin)
    (function : Function) :
    isModuleInitializer (function.renameLocals names) = isModuleInitializer function := by
  have same (name : Ident) : names.to name = EmitC.LP64ClightContext.sourceIdentifier "builtin" ↔
      name = EmitC.LP64ClightContext.sourceIdentifier "builtin" := by
    conv => lhs; rw [← show names.to _ = _ from fixes]
    exact names.to_inj
  obtain ⟨returnType, convention, parameters, variables, temporaries, body⟩ := function
  refine congrArg (· && EmitC.Program.isObjectPointer returnType) ?_
  rcases parameters with _ | ⟨⟨name, type⟩, _ | ⟨second, rest⟩⟩
  · rfl
  · cases type with
    | int size sign attributes =>
      cases size <;> cases sign <;> first | exact decide_eq_decide.mpr (same name) | rfl
    | _ => rfl
  · cases type with
    | int size sign attributes => cases size <;> cases sign <;> rfl
    | _ => rfl

/-- A definition that resolves a declaration does so with the local names of both renamed. -/
theorem GlobDef.LinksTo.renameLocals {own : Function → Bool} {names : Renaming}
    (kept : ∀ function : Function, own (function.renameLocals names) = own function)
    {declaration definition : GlobDef} (links : declaration.LinksTo own definition) :
    (declaration.renameLocals names).LinksTo own (definition.renameLocals names) := by
  cases links with
  | same => exact .same _
  | @function declaration function declares =>
    match declaration, declares with
    | .function (.external (.external _ _) _ _ _), declares =>
      refine .function ?_
      simpa only [GlobDef.renameLocals, Fundef.renameLocals, GlobDef.DeclaresFunction,
        Function.renameLocals, renameDeclarations_types] using declares
  | own is other type =>
    refine .own ((kept _).trans is) ((kept _).trans other) ?_
    simpa only [ClightSemantics.functionType, Function.renameLocals, renameDeclarations_types]
      using type
  | «variable» declared info readonly volatile =>
    exact .variable declared info readonly volatile

/-- **A program that contains the file with its local names renamed contains the file up to local
names.** The renamings leave the names of the definitions of the program alone, the name `builtin` of
the parameter of a module initializer, and every definition of a runtime function. -/
theorem ProgramInput.Contains.of_renameLocals {program file : ProgramInput}
    {renamings : Ident → Renaming} (contains : program.Contains (file.renameLocals renamings))
    (fixes : ∀ name, (renamings name).Fixes program)
    (builtin : ∀ name, (renamings name).FixesBuiltin)
    (runtime : ∀ entry ∈ file.definitions, IsRuntime entry →
      entry.2.renameLocals (renamings entry.1) = entry.2) :
    program.ContainsUpToLocals file := by
  refine ⟨fun name => (renamings name).symm, fun name => (fixes name).symm, ?_⟩
  refine { definitions := ?_, nodup := ?_, compositeTypes := contains.compositeTypes,
           main := contains.main, runtime := ?_ }
  · rintro ⟨name, definition⟩ member
    obtain ⟨other, present, links⟩ := contains.definitions
      (name, definition.renameLocals (renamings name)) (List.mem_map.mpr ⟨_, member, rfl⟩)
    refine ⟨other.renameLocals (renamings name).symm, List.mem_map.mpr ⟨_, present, rfl⟩, ?_⟩
    have linked := links.renameLocals (Function.isModuleInitializer_renameLocals (builtin name).symm)
    rwa [definition.renameLocals_symm] at linked
  · have names : (program.renameLocals fun name => (renamings name).symm).definitions.map Prod.fst =
        program.definitions.map Prod.fst := by
      rw [ProgramInput.renameLocals, List.map_map]
      rfl
    rw [names]
    exact contains.nodup
  · rintro ⟨name, definition⟩ member isRuntime
    have same : definition.renameLocals (renamings name) = definition :=
      runtime _ member isRuntime
    have present := contains.runtime (name, definition)
      (List.mem_map.mpr ⟨_, member, Prod.ext rfl same⟩) isRuntime
    refine List.mem_map.mpr ⟨_, present, Prod.ext rfl ?_⟩
    have original := definition.renameLocals_symm (renamings name)
    rwa [same] at original

/-- **The program has every function of a file that it contains up to local names**, with some local
names, when the function initializes no module. -/
theorem ProgramInput.ContainsUpToLocals.function_mem {program file : ProgramInput}
    (contains : program.ContainsUpToLocals file) {name : Ident} {function : Function}
    (member : (name, .function (.internal function)) ∈ file.definitions)
    (ordinary : isModuleInitializer function = false) :
    ∃ names : Renaming, names.Fixes program ∧
      (name, .function (.internal (function.renameLocals names))) ∈ program.definitions := by
  obtain ⟨renamings, fixes, contains⟩ := contains
  obtain ⟨⟨other, definition⟩, present, equal⟩ :=
    List.mem_map.mp (contains.mem member (.internal ordinary))
  obtain ⟨rfl, renamed⟩ := Prod.mk.inj equal
  refine ⟨(renamings other).symm, (fixes other).symm, ?_⟩
  have original := definition.renameLocals_symm (renamings other)
  rw [show definition.renameLocals (renamings other) = _ from renamed] at original
  exact original ▸ present

end CertiLean.CompCert.V318.Clight
