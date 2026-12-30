/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Layers.Forward
import CertiLean.Tactic.Certify.Linked

/-!
# A call of an exported Lean function is an ordinary call

`String.Internal.isEmpty` is `@[extern "lean_string_isempty"]`, and `String.Internal.isEmptyImpl` is
the Lean function that `@[export lean_string_isempty]` gives that C name.

* `callsIsEmpty` calls the extern. `certilean callsIsEmpty with_imports` certifies it over the C
  file that defines `lean_string_isempty` with the body of the implementation.
  `callsIsEmpty_runs` says what the certificate is for the LCNF that Lean compiled, which calls the
  extern: every run of it in which the step of the extern is the run of the implementation's LCNF
  is a run of the C function. This is one instance of `Runtime.exec_exportCalls`, with its premise
  `Source.Implements` met.
* A pair of an extern and an exported function whose types differ, whose borrowed parameters
  differ, where the extern has an erased parameter (which its C call leaves out), or where two
  functions have the C name is refused with the reason, and the call stays a call of an unknown C
  function.
* The call of the extern keeps its C text, a partial application keeps its boxed wrapper, and
  `unlinkCallees` restores the C file exactly, also when the caller's module does not import the
  implementation, when it knows its name without its C name, and when the runtime library stands
  between the two (`Array.toList`).
-/

namespace CertiLean.Tactic.LinkedExportsTests

open Lean Lean.Compiler.LCNF CertiLean.Tactic

/-! ## One caller from end to end -/

/-- A caller of an extern that a Lean function implements. -/
def callsIsEmpty (s : String) : Bool := String.Internal.isEmpty s

#guard_msgs (drop warning, drop info) in
certilean callsIsEmpty with_imports

/-- The impure LCNF declaration that Lean compiled for a function of this module, prepared as the C
emitter prepares it (`EmitC.Resolve.internalizeDeclarations`): with its variables numbered, here
from the first number that the recording of the certificate has for the function. -/
elab "emitted_declaration% " function:ident recording:ident : term => do
  let name ← realizeGlobalConstNoOverload function
  let some declaration ← getLocalImpureDecl? name
    | throwError "no impure LCNF declaration of {function}"
  let recording ← Certify.evalRecording (← realizeGlobalConstNoOverload recording)
  let some recorded := recording.internalized.declarations.find? (·.name == name)
    | throwError "the recording has no declaration of {function}"
  let some (Name.num namePrefix idx) := recorded.params[0]?.map (·.fvarId.name)
    | throwError "the recording has no parameter of {function}"
  let saved ← getNGen
  setNGen { namePrefix, idx }
  let numbered ← CompilerM.run (phase := .impure) <|
    EmitC.Resolve.internalizeDeclarations #[declaration]
  setNGen saved
  return toExpr numbered.declarations[0]!

/-- The LCNF that Lean compiled for `callsIsEmpty`: it calls the extern. -/
def own : Decl .impure := emitted_declaration% callsIsEmpty callsIsEmpty.certified.record

/-- info: true -/
#guard_msgs in
#eval match own.value with
  | .code (.let binding _) => (binding.value matches .fap ``String.Internal.isEmpty ..)
  | _ => false

/-- The resolution of the linker: the one extern to its implementation. -/
def resolve (f : Name) : Option Source.ResolvedCall :=
  if f = ``String.Internal.isEmpty then some { function := ``String.Internal.isEmptyImpl } else none

/-- The compiler's own program: `own` and the implementation. -/
noncomputable def program : List (Decl .impure) :=
  [own, callsIsEmpty.certified.callee.String.Internal.isEmptyImpl.input.declaration]

/-- The certified program is the compiler's own with the call of the extern redirected. -/
theorem linked_program :
    program.map (Source.mapBody (Source.redirect resolve)) =
      [callsIsEmpty.certified.input,
        callsIsEmpty.certified.callee.String.Internal.isEmptyImpl.input].map
          EndToEnd.Closing.Input.declaration := by
  rfl

/--
info: 'CertiLean.Tactic.LinkedExportsTests.linked_program' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms linked_program

/-! ## The certificate read for the LCNF that Lean compiled -/

section Runs

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd
open CertiLean.Tactic.Certify.ArrayCall (ReadTie StringsDefined)

/-- The source primitives of the claim of `callsIsEmpty`. -/
abbrev primitives : CertiLean.Runtime.Primitives := Source.Model.prims.withArrayCalls

/-- The premise of `Runtime.exec_exportCalls` holds for the resolution of the linker: the program
declares the implementation and not the extern, and the source model has no step for the extern. -/
theorem implements : Source.Implements
    (rt := CertiLean.Runtime.model
      (primitives.withPartialApply (GlobalInfo.ofDecls program)))
    resolve program primitives.call where
  declared f target found := by
    unfold resolve at found
    split at found
    · cases found
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
    · cases found
  kept d member := by
    simp only [program, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl
  unmodeled f target found vs s s' r step := by
    unfold resolve at found
    split at found
    · rename_i named
      subst named
      exact Source.Model.not_call_withArrayCalls_prims (by decide +kernel) (by decide +kernel) step
    · cases found

/-- **The certificate of `callsIsEmpty` for the LCNF that Lean compiled.** Take every terminating
run of the body `code` of the compiler's own declaration `own`, which calls the extern
`String.Internal.isEmpty`, where each such step is the run of the LCNF of
`String.Internal.isEmptyImpl`. It is a run of the C function of `callsIsEmpty`, which calls the
function `lean_string_isempty` of the same C file, under the premises and with the conclusion of
`callsIsEmpty.certified.refines`. -/
theorem callsIsEmpty_runs (code : Code .impure) (compiled : own.value = .code code)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
    (arguments : List CertiLean.Runtime.Value)
    (state entryState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value)
    (bodyState : CertiLean.Runtime.State)
    (typed : ParametersTyped own.params.toList arguments)
    (big : countedBigArgumentsAt (program.map (Source.mapBody (Source.redirect resolve)))
      (marksOf [(``callsIsEmpty, [0]), (``String.Internal.isEmptyImpl, [0])]) own.name arguments state)
    (bound : bindParams (CertiLean.Runtime.model (primitives.exportCalls resolve program))
      own.params.toList arguments (Source.Model.enter state) = some entryState)
    (run : Exec (CertiLean.Runtime.model (primitives.exportCalls resolve program)) .empty entryState
      code (.returned result bodyState)) :
    ClightCallRunAt (WithCounts 0 fun allocation state memory =>
        MpzTied (MpzGhost.withMalloc entry entryHeap).headed entry allocation state memory ∧
          ReadTie (StringsDefined callsIsEmpty.certified.program) allocation state memory)
      callsIsEmpty.certified.program
      (contractArrayRuntimeOver (dispatcher callsIsEmpty.certified.program)
        (MpzGhost.withMalloc entry entryHeap).headed)
      dispatcherIds callsIsEmpty.certified.function (GeneratedValueType · own.type) arguments state
      (Source.Model.leave state bodyState) result := by
  have linked := CertiLean.Runtime.exec_exportCalls implements run
  rw [CertiLean.Runtime.bindParams_exportCalls] at bound
  have body : Source.redirect resolve code = callsIsEmpty.certified.code := by
    have : own.value = .code code := compiled
    cases this
    rfl
  rw [body] at linked
  rw [linked_program] at linked bound big
  exact callsIsEmpty.certified.refines entry entryHeap arguments state entryState result bodyState
    typed big bound linked

/--
info: 'CertiLean.Tactic.LinkedExportsTests.callsIsEmpty_runs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms callsIsEmpty_runs

end Runs

/-! ## What the linker refuses, with the reason -/

/-- An extern whose exported function has another type. -/
@[extern "test_exports_type"] opaque declaredType (n : Nat) : Nat
/-- The function of another type with the C name of `declaredType`. -/
@[export test_exports_type] def otherType (n : Nat) : Bool := n == 0
/-- Calls `declaredType`. -/
def callsType (n : Nat) : Nat := declaredType n

/-- An extern that borrows its argument, which the exported function takes. -/
@[extern "test_exports_borrow"] opaque declaredBorrow (s : @& String) : Bool
/-- The function that owns the argument that `declaredBorrow` borrows. -/
@[export test_exports_borrow] def otherBorrow (s : String) : Bool := s.isEmpty
/-- Calls `declaredBorrow`. -/
def callsBorrow (s : String) : Bool := declaredBorrow s

/-- An extern with an erased parameter, which its C call leaves out. -/
@[extern "test_exports_erased"] opaque declaredErased (α : Type) (xs : List α) : Nat
/-- The C function of `declaredErased`, which takes the erased parameter. -/
@[export test_exports_erased] def takesErased (α : Type) (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | _ => 1
/-- Calls `declaredErased`. -/
def callsErased (xs : List Nat) : Nat := declaredErased Nat xs

/-- An extern whose C name two functions have. -/
@[extern "test_exports_two"] opaque declaredTwo (n : Nat) : Nat
/-- The first function with the C name of `declaredTwo`. -/
@[export test_exports_two] def firstOfTwo (n : Nat) : Nat := n + 1
/-- The second function with the C name of `declaredTwo`. -/
@[export test_exports_two] def secondOfTwo (n : Nat) : Nat := n + 2
/-- Calls `declaredTwo`. -/
def callsTwo (n : Nat) : Nat := declaredTwo n

/-- An extern that no Lean function implements. -/
@[extern "test_exports_none"] opaque declaredNone (n : Nat) : Nat
/-- Calls `declaredNone`. -/
def callsNone (n : Nat) : Nat := declaredNone n

/--
error: no imported body linked for CertiLean.Tactic.LinkedExportsTests.callsType
  CertiLean.Tactic.LinkedExportsTests.declaredType: CertiLean.Tactic.LinkedExportsTests.otherType is exported under the C name test_exports_type for CertiLean.Tactic.LinkedExportsTests.declaredType, but CertiLean.Tactic.LinkedExportsTests.declaredType and CertiLean.Tactic.LinkedExportsTests.otherType have different types
-/
#guard_msgs in
certilean callsType with_imports

/--
error: no imported body linked for CertiLean.Tactic.LinkedExportsTests.callsBorrow
  CertiLean.Tactic.LinkedExportsTests.declaredBorrow: CertiLean.Tactic.LinkedExportsTests.otherBorrow is exported under the C name test_exports_borrow for CertiLean.Tactic.LinkedExportsTests.declaredBorrow, but CertiLean.Tactic.LinkedExportsTests.declaredBorrow and CertiLean.Tactic.LinkedExportsTests.otherBorrow borrow different parameters
-/
#guard_msgs in
certilean callsBorrow with_imports

/--
error: no imported body linked for CertiLean.Tactic.LinkedExportsTests.callsErased
  CertiLean.Tactic.LinkedExportsTests.declaredErased: CertiLean.Tactic.LinkedExportsTests.takesErased is exported under the C name test_exports_erased for CertiLean.Tactic.LinkedExportsTests.declaredErased, but CertiLean.Tactic.LinkedExportsTests.declaredErased has an erased parameter, which its C call leaves out
-/
#guard_msgs in
certilean callsErased with_imports

/--
error: no imported body linked for CertiLean.Tactic.LinkedExportsTests.callsTwo
  CertiLean.Tactic.LinkedExportsTests.declaredTwo: several functions are exported under the C name test_exports_two for CertiLean.Tactic.LinkedExportsTests.declaredTwo: #[CertiLean.Tactic.LinkedExportsTests.secondOfTwo, CertiLean.Tactic.LinkedExportsTests.firstOfTwo]
-/
#guard_msgs in
certilean callsTwo with_imports

/-- error: no imported body linked for CertiLean.Tactic.LinkedExportsTests.callsNone -/
#guard_msgs in
certilean callsNone with_imports

/-! ## What the linker links, and what it leaves behind -/

/-- A forward declaration can name an abbreviation for its function type. -/
abbrev Transform := Nat → Nat

/-- An extern that a function of its own module implements. -/
@[extern "test_exports_local"] opaque declaredLocal : Transform
/-- The implementation of `declaredLocal`. -/
@[export test_exports_local] def implementsLocal (n : Nat) : Nat := n + 3
/-- Calls `declaredLocal`. -/
def callsLocal (n : Nat) : Nat := declaredLocal n

/-- Builds a closure of an extern: its C names the boxed wrapper of the extern. -/
def appliesPartially (n : Nat) : (String → Bool) × Nat := (String.Internal.isEmpty, n)

/-- Calls the runtime function that forwards to `Array.toListImpl`. -/
def callsToList (xs : Array Nat) : List Nat := xs.toList

/-- Calls the runtime function that forwards to `List.toArrayImpl`. -/
def callsMk (xs : List Nat) : Array Nat := Array.mk xs

/-- The C text of `root` and of the local declarations that it reaches, with the main module `m`. -/
def textOf (m root : Name) : CoreM String := do
  let (used, _) ← collectUsedDecls #[root]
  emitCForDecls m (#[root] ++ (used.map (·.name)).filter (· != root))

/-- The lines of `text` with one of the C names `symbols`, trimmed. -/
def linesWith (symbols : List String) (text : String) : List String :=
  ((text.splitOn "\n").filter fun line => symbols.any fun symbol =>
    (line.splitOn symbol).length > 1).map fun line => line.trimAscii.toString

/-- What `linkReport` returns. -/
abbrev Report :=
  Array (Name × Array Name) × Array (Name × String) × Bool × List String × List String

/-- Links the callees of `root`: the functions linked, each with the declarations whose calls it
changed; those not linked, with the reason; whether the C of the unit is, after `unlinkCallees`,
what it was; and the lines with `symbols` before and after linking. -/
def linkReport (root : Name) (symbols : List String) (source? : Option Environment := none) :
    CoreM Report := do
  let m ← getMainModule
  let before ← textOf m root
  let (linked, refused) ← Decide.linkCallees root 64 source? true
  let after ← textOf m root
  Decide.unlinkCallees linked
  let restored ← textOf m root
  return (linked.map fun link => (link.callee, link.redirected.map (·.name)), refused,
    before == restored, linesWith symbols before, linesWith symbols after)

-- The call keeps its text, and the unit defines the C function.
/--
info: (#[(`String.Internal.isEmptyImpl, #[`CertiLean.Tactic.LinkedExportsTests.callsIsEmpty])], #[], true,
  ["uint8_t lean_string_isempty(lean_object*);", "v___x_2_ = lean_string_isempty(v_s_1_);"],
  ["LEAN_EXPORT uint8_t lean_string_isempty(lean_object*);", "v___x_2_ = lean_string_isempty(v_s_1_);",
    "LEAN_EXPORT uint8_t lean_string_isempty(lean_object* v_s_3_){"])
-/
#guard_msgs in
#eval linkReport ``callsIsEmpty ["lean_string_isempty"]

-- An implementation in the same module needs no link.
/--
info: (#[(`CertiLean.Tactic.LinkedExportsTests.implementsLocal, #[`CertiLean.Tactic.LinkedExportsTests.callsLocal])], #[],
  true, ["lean_object* test_exports_local(lean_object*);", "v___x_3_ = test_exports_local(v_n_2_);"],
  ["LEAN_EXPORT lean_object* test_exports_local(lean_object*);",
    "LEAN_EXPORT lean_object* test_exports_local(lean_object* v_n_1_){", "v___x_5_ = test_exports_local(v_n_4_);"])
-/
#guard_msgs in
#eval linkReport ``callsLocal ["test_exports_local"]

-- The closure keeps the boxed wrapper of the extern, whose body calls the implementation.
/--
info: (#[(`String.Internal.isEmpty._boxed, #[]), (`String.Internal.isEmptyImpl, #[`String.Internal.isEmpty._boxed])], #[],
  true,
  ["lean_object* l_String_Internal_isEmpty___boxed(lean_object*);",
    "static const lean_closure_object lp_certiLean_CertiLean_Tactic_LinkedExportsTests_appliesPartially___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_Internal_isEmpty___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };"],
  ["static const lean_closure_object lp_certiLean_CertiLean_Tactic_LinkedExportsTests_appliesPartially___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_Internal_isEmpty___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };",
    "LEAN_EXPORT lean_object* l_String_Internal_isEmpty___boxed(lean_object*);",
    "LEAN_EXPORT uint8_t lean_string_isempty(lean_object*);",
    "LEAN_EXPORT lean_object* l_String_Internal_isEmpty___boxed(lean_object* v_s_5_){",
    "v_res_6_ = lean_string_isempty(v_s_5_);", "LEAN_EXPORT uint8_t lean_string_isempty(lean_object* v_s_8_){"])
-/
#guard_msgs in
#eval linkReport ``appliesPartially ["lean_string_isempty", "isEmpty___boxed"]

-- Each function of `runtimeForwards` calls a C function that one Lean function is exported as, and
-- no Lean function is exported under its own C name.
/--
info: #[("lean_array_to_list", #[], "lean_array_to_list_impl", #[`Array.toListImpl]),
  ("lean_array_mk", #[], "lean_list_to_array", #[`List.toArrayImpl])]
-/
#guard_msgs in
#eval show CoreM _ from do
  let exported := Decide.exportedFunctions #[← getEnv]
  let named (symbol : String) := exported.getD (.mkSimple symbol) #[]
  let mut rows := #[]
  for (symbol, target) in Decide.runtimeForwards do
    rows := rows.push (symbol, named symbol, target, named target)
  return rows

-- The runtime function is defined as the call of the exported function that it makes.
/--
info: (#[(`Array.toListImpl, #[`CertiLean.Tactic.LinkedExportsTests.callsToList]), (`Array.toListImpl._redArg, #[]),
    (`_private.Init.Data.Array.Basic.0.Array.foldrMUnsafe.fold._at_.Array.toListImpl.spec_0._redArg, #[])],
  #[], true, ["lean_object* lean_array_to_list(lean_object*);", "v___x_2_ = lean_array_to_list(v_xs_1_);"],
  ["LEAN_EXPORT lean_object* lean_array_to_list_impl(lean_object*, lean_object*);",
    "LEAN_EXPORT lean_object* lean_array_to_list(lean_object*);", "v___x_2_ = lean_array_to_list(v_xs_1_);",
    "LEAN_EXPORT lean_object* lean_array_to_list_impl(lean_object* v_00_u03b1_3_, lean_object* v_as_4_){",
    "LEAN_EXPORT lean_object* lean_array_to_list(lean_object* v_self_6_){",
    "v_result_8_ = lean_array_to_list_impl(v_00_u03b1_7_, v_self_6_);"])
-/
#guard_msgs in
#eval linkReport ``callsToList ["lean_array_to_list"]

/--
info: (#[(`List.toArrayImpl, #[`CertiLean.Tactic.LinkedExportsTests.callsMk]), (`List.lengthTR._redArg, #[]),
    (`List.lengthTRAux._redArg, #[]), (`List.toArrayAux._redArg, #[])],
  #[], true, ["lean_object* lean_array_mk(lean_object*);", "v___x_2_ = lean_array_mk(v_xs_1_);"],
  ["LEAN_EXPORT lean_object* lean_list_to_array(lean_object*, lean_object*);",
    "LEAN_EXPORT lean_object* lean_array_mk(lean_object*);", "v___x_2_ = lean_array_mk(v_xs_1_);",
    "LEAN_EXPORT lean_object* lean_list_to_array(lean_object* v_00_u03b1_3_, lean_object* v_xs_4_){",
    "LEAN_EXPORT lean_object* lean_array_mk(lean_object* v_toList_8_){",
    "v_result_10_ = lean_list_to_array(v_00_u03b1_9_, v_toList_8_);"])
-/
#guard_msgs in
#eval linkReport ``callsMk ["lean_array_mk", "lean_list_to_array"]

/-- Links a caller of the `@[extern]` function `f`, compiled in an environment with the imports
`imports` at the level `level`: whether this environment has a module index for the implementation
`g` and whether it has its export name, and the link report. -/
def reportIn (imports : Array Import) (level : OLeanLevel) (f g : Name) (symbol : String) :
    CoreM ((Bool × Bool) × Report) := do
  let source ← getEnv
  let type := (← getConstInfo f).type
  unsafe enableInitializersExecution
  let env ← importModules imports {} (loadExts := true) (level := level)
  let report : CoreM _ := do
    let caller := `caller
    addAndCompile <| .defnDecl {
      name := caller, levelParams := [], type, value := mkConst f
      hints := .abbrev, safety := .safe }
    let env ← getEnv
    return (((env.getModuleIdxFor? g).isSome, (getExportNameFor? env g).isSome),
      ← linkReport caller [symbol] (some source))
  return (← report.run (← read) { env }).1

-- A caller whose module does not import the implementation.
/--
info: ((false, false), #[(`String.Internal.isEmptyImpl, #[`caller])], #[], true,
  ["uint8_t lean_string_isempty(lean_object*);", "v___x_2_ = lean_string_isempty(v_s_1_);"],
  ["LEAN_EXPORT uint8_t lean_string_isempty(lean_object*);", "v___x_2_ = lean_string_isempty(v_s_1_);",
    "LEAN_EXPORT uint8_t lean_string_isempty(lean_object* v_s_3_){"])
-/
#guard_msgs in
#eval reportIn #[{ module := `Init.Data.String.Bootstrap }] .private ``String.Internal.isEmpty
  ``String.Internal.isEmptyImpl "lean_string_isempty"

-- A caller whose module has a module index for the implementation and not its export name: the
-- module of the implementation is loaded for its IR only, through a `meta import`.
/--
info: ((true, false),
  #[(`String.Internal.foldlImpl, #[`caller]),
    (`WellFounded.opaqueFix₃._at_.String.Internal.foldlImpl.spec_0._redArg, #[])],
  #[], true,
  ["lean_object* lean_string_foldl(lean_object*, lean_object*, lean_object*);",
    "v___x_4_ = lean_string_foldl(v_f_1_, v_init_2_, v_s_3_);"],
  ["LEAN_EXPORT lean_object* lean_string_foldl(lean_object*, lean_object*, lean_object*);",
    "v___x_4_ = lean_string_foldl(v_f_1_, v_init_2_, v_s_3_);",
    "LEAN_EXPORT lean_object* lean_string_foldl(lean_object* v_f_5_, lean_object* v_init_6_, lean_object* v_s_7_){"])
-/
#guard_msgs in
#eval reportIn #[{ module := `Init.Data.String.Bootstrap },
    { module := `Init.Data.Format.Instances, isMeta := true }] .exported
  ``String.Internal.foldl ``String.Internal.foldlImpl "lean_string_foldl"

end CertiLean.Tactic.LinkedExportsTests
