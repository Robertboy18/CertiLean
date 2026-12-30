/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.OrderedRuns
public import CertiLean.EndToEnd.EntryCheck.Render
public import CertiLean.Simulation.Concrete.Main.Ops

import all Lean.Setup

/-! # A global supplied by an IO initializer

A declaration with an IO initializer has no function body under the
global's name. Its module calls the registered function, checks the
error flag, and only on success assigns, marks and releases.
-/

@[expose] public section

namespace CertiLean.EndToEnd.IOPublication

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.InitializationClight

/-- The generated-main layer has no rule for marking a pointer, even
when the object and the payload are completely initialized. -/
theorem no_pointer {base : Runtime.Interface} {layer : GeneratedMain.Layer base}
    {b : Block} {off : Offset} {m n : Memory.State} {trace : base.Trace} {result : Value} :
    ¬ GeneratedMain.Call base LP64ClightContext.context layer
      (GeneratedMain.markPersistentExternal LP64ClightContext.context)
      [.pointer b off] m trace result n := by
  generalize eq : GeneratedMain.markPersistentExternal LP64ClightContext.context = external
  intro call
  cases call <;> try exact absurd eq (by decide)
  rw [GeneratedMain.importedInitializerExternal, ToClight.externalFunction_eq] at eq
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  split at eq <;> cases eq

/-- The exact statement group for a successful object result, including
the early error return which precedes the assignment. -/
def statements (slot supplier : String) : List Statement :=
  withErrRet (Direct.runtimeCall supplier InitializationClight.objectPointer []) ++
    [assignIoValue slot InitializationClight.objectPointer none, markPersistent slot, decrementResult]

/-- An initializer's statements remain consecutive in declaration order. -/
private theorem contiguous {α β ε : Type} {f : α → Except ε (List β)}
    {xs : List α} {d : α} {part : List β} {parts : List (List β)}
    (inside : d ∈ xs) (one : f d = .ok part) (all : xs.mapM f = .ok parts) :
    ∃ before after, parts.flatten = before ++ part ++ after := by
  induction xs generalizing parts with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at all
    cases hx : f x with
    | error => simp [hx, bind, Except.bind] at all
    | ok ys =>
      cases hxs : xs.mapM f with
      | error => simp [hx, hxs, bind, Except.bind] at all
      | ok rest =>
        simp [hx, hxs, bind, Except.bind, pure, Except.pure] at all
        subst parts
        rcases List.mem_cons.mp inside with eq | mem
        · cases eq
          cases hx.symm.trans one
          exact ⟨[], rest.flatten, rfl⟩
        · obtain ⟨before, after, same⟩ := ih mem hxs
          exact ⟨ys ++ before, after, by simp only [List.flatten_cons, same, List.append_assoc]⟩

/-- The runtime initializer of a module and the sole initializer of a
plain file both use the built-in actions. A compile-time initializer uses
only ordinary actions and is the module's second section. -/
def primary (env : Resolve.EmitEnvironment) (name : Name) : Bool :=
  !(env.isModule && env.isMarkedMeta name)

/-- Locate the phase selected for a local declaration. The legacy entry
of a module just calls the other two sections. -/
private theorem sectionFor {moduleName : Name} {env : Resolve.EmitEnvironment}
    {decls : Array (Decl .impure)} {program : InitializationClight.Program}
    (built : build moduleName env decls = .ok program) (name : Name) :
    ∃ head rest phases,
      (if primary env name then program.sections else program.sections.tail) = head :: rest ∧
      phaseSection moduleName env decls phases = .ok head ∧
      (phases == .all || ((phases == .comptime) == env.isMarkedMeta name)) = true ∧
      (phases != .comptime) = primary env name := by
  lowering_cases built [build] with module runtime comptime legacy
  all_goals subst built
  · cases hmeta : env.isMarkedMeta name
    · exact ⟨runtime, [comptime, legacy], .runtime, by simp [primary, hmodule, hmeta],
        hruntime, rfl, by unfold primary; rw [hmodule, hmeta]; rfl⟩
    · exact ⟨comptime, [legacy], .comptime, by simp [primary, hmodule, hmeta],
        hcomptime, rfl, by unfold primary; rw [hmodule, hmeta]; rfl⟩
  · exact ⟨runtime, [], .all, by simp [primary, hmodule], hruntime, rfl,
      by simp [primary, hmodule]; rfl⟩

/-- The emitted group occurs unchanged in this declaration's own phase,
with the module guard, imports and other declarations retained. -/
theorem in_file {input : Closing.Input} {d : Decl .impure} {group : List Statement} {first : Bool}
    (inside : d ∈ input.resolved.localDeclarations.toList)
    (side : primary input.resolved.environment d.name = first)
    (emitted : declarationStatements input.resolved.environment d first = .ok group) :
    ∃ head rest before after,
      (if first then input.programCertificate.clight.sections.initialization.sections
       else input.programCertificate.clight.sections.initialization.sections.tail) = head :: rest ∧
      head.statements = before ++ group ++ after := by
  obtain ⟨head, rest, phases, parts, built, take, builtin⟩ :=
    sectionFor input.programCertificate.clight.initializationBuild_eq d.name
  rw [side] at parts builtin
  obtain ⟨imports, locals, _, localSteps, _, _, _, _, body⟩ := phaseSection_decompose built
  unfold localStatements at localSteps
  simp only [bind, Except.bind, pure, Except.pure] at localSteps
  split at localSteps
  · cases localSteps
  · rename_i groups ran
    cases localSteps
    obtain ⟨before, after, segmented⟩ := contiguous (part := group) inside (by
      rw [take, builtin]
      exact emitted) ran
    rw [segmented] at body
    have spread (prior : List Statement)
        (full : head.statements = prior ++ (before ++ group ++ after) ++ [.return okZero]) :
        ∃ left right, head.statements = left ++ group ++ right := by
      exact ⟨prior ++ before, after ++ [.return okZero], by simpa only [List.append_assoc] using full⟩
    obtain ⟨left, right, same⟩ := spread _ body
    exact ⟨head, rest, left, right, parts, same⟩

/-- The generated-main extension admits a heap mark only when its
underlying runtime has already supplied that very call. -/
theorem mark_iff_base {base : Runtime.Interface} {layer : GeneratedMain.Layer base}
    {b : Block} {off : Offset} {m n : Memory.State} {trace : base.Trace} {result : Value} :
    (GeneratedMain.extend base LP64ClightContext.context layer).externalCall
      (GeneratedMain.markPersistentExternal LP64ClightContext.context)
      [.pointer b off] m trace result n ↔
    base.externalCall (GeneratedMain.markPersistentExternal LP64ClightContext.context)
      [.pointer b off] m trace result n :=
  ⟨fun h => Or.resolve_right h no_pointer, Or.inl⟩

/-- A function bearing this attribute is omitted independently of its
LCNF body. The real implementation belongs to the registered supplier. -/
theorem omitted {context : Direct.Context} {d : Decl .impure}
    (marked : (Direct.requireFunction context d.name).toOption.map
      (·.hasInitAttribute) = some true) :
    Direct.emitFunctionDefinition context d = .ok none := by
  cases found : Direct.requireFunction context d.name with
  | error e => rw [found] at marked; contradiction
  | ok info =>
    rw [found] at marked
    have init : info.hasInitAttribute = true := Option.some.inj marked
    simp only [Direct.emitFunctionDefinition, found, init, Bool.true_or,
      ite_true, bind, Except.bind, pure, Except.pure]

/-- The recorded IO supplier and its concrete statement group are in
one generated file. No function with the global's name occurs as the
emission of a declaration in this same context. -/
def Assigned (input : Closing.Input) (name : Name) (slot : String) (fn : Option Name)
    (first : Bool) : Prop :=
  let context := input.resolved.context input.runtime
  let env := input.resolved.environment
  let supplier := input.definition.name
  let code := statements slot supplier
  (∀ d : Decl .impure, d.name = name → Direct.emitFunctionDefinition context d = .ok none) ∧
    Direct.emitFunctionDefinition context input.declaration = .ok (some input.definition) ∧
    fn = some input.declaration.name ∧
    Resolve.cName env input.declaration.name = .ok supplier ∧
    Resolve.cName env name = .ok slot ∧
    (∃ d ∈ input.resolved.localDeclarations.toList, d.name = name ∧
      declarationStatements env d first = .ok code ∧
      Initialization.declarationInitializationText env d first =
        .ok (renderStatements code)) ∧
    ∃ head rest before after,
      (if first then input.programCertificate.clight.sections.initialization.sections
       else input.programCertificate.clight.sections.initialization.sections.tail) = head :: rest ∧
      head.statements = before ++ code ++ after

/-- The supplier selected by an ordinary `initialize` declaration. -/
def Registered (input : Closing.Input) (name : Name) (slot : String) : Prop :=
  Assigned input name slot (input.resolved.environment.initFnName? name) true

/-- Lean gives a built-in initializer precedence when generating the built-in phase.
The chosen action must have the very definition checked in the recorded file. -/
def Selected (input : Closing.Input) (name : Name) (slot : String) : Prop :=
  let env := input.resolved.environment
  let first := primary env name
  Assigned input name slot ((if first then env.builtinInitFnName? name else none) <|>
    env.initFnName? name) first

/-- Resolve the object-valued branch from small, independently checked
facts, without unfolding the whole module environment at once. -/
theorem of_selected {env : Resolve.EmitEnvironment} {d : Decl .impure} {slot supplier : String}
    {fn : Name} {first : Bool}
    (global : Resolve.cName env d.name = .ok slot)
    (notUnitBuiltin : env.isIOUnitBuiltinInitFn d.name = false)
    (notUnit : env.isIOUnitInitFn d.name = false)
    (constant : d.params.isEmpty = true)
    (chosen : ((if first then env.builtinInitFnName? d.name else none) <|>
      env.initFnName? d.name) = some fn)
    (entry : Resolve.cName env fn = .ok supplier)
    (type : ofImpureType d.type = .ok InitializationClight.objectPointer)
    (scalar : Initialization.isScalarType d.type = false)
    (object : Initialization.isObjType d.type = true) :
    declarationStatements env d first = .ok (statements slot supplier) := by
  simp only [declarationStatements, global, notUnitBuiltin, notUnit, constant, chosen,
    entry, type, scalar, object, bind, Except.bind, Except.mapError, pure, Except.pure,
    Bool.and_false, Bool.or_false, Bool.false_eq_true, ite_false, ite_true]
  rfl

/-- With no built-in supplier, the ordinary initialization action is selected. -/
theorem of_object {env : Resolve.EmitEnvironment} {d : Decl .impure} {slot supplier : String}
    {fn : Name}
    (global : Resolve.cName env d.name = .ok slot)
    (notUnitBuiltin : env.isIOUnitBuiltinInitFn d.name = false)
    (notUnit : env.isIOUnitInitFn d.name = false)
    (constant : d.params.isEmpty = true)
    (ordinary : env.builtinInitFnName? d.name = none)
    (init : env.initFnName? d.name = some fn)
    (entry : Resolve.cName env fn = .ok supplier)
    (type : ofImpureType d.type = .ok InitializationClight.objectPointer)
    (scalar : Initialization.isScalarType d.type = false)
    (object : Initialization.isObjType d.type = true) :
    declarationStatements env d true = .ok (statements slot supplier) := by
  exact of_selected (first := true) global notUnitBuiltin notUnit constant (by rw [ordinary, init]; rfl)
    entry type scalar object

/-- No ordinary function certificate in the same context can select
the global as its target. Only the supplying function has such a body. -/
theorem Registered.no_input {input : Closing.Input} {name : Name} {slot : String}
    (located : Registered input name slot) (candidate : Closing.Input)
    (same : candidate.resolved.context candidate.runtime = input.resolved.context input.runtime) :
    candidate.declaration.name ≠ name := by
  intro named
  have omitted := located.1 candidate.declaration named
  rw [← same, candidate.definition_eq] at omitted
  cases omitted

/-- Check the declaration at its actual index and use the certificate
of the supplier to locate the matching phase section and output text. -/
theorem assigned {input : Closing.Input} {name : Name} {slot : String}
    {index : Nat} {d : Decl .impure}
    (member : input.resolved.localDeclarations.toList[index]? = some d)
    (named : d.name = name)
    {first : Bool} (side : primary input.resolved.environment name = first)
    (marked : (Direct.requireFunction (input.resolved.context input.runtime) name).toOption.map
      (·.hasInitAttribute) = some true)
    {fn : Option Name} (init : fn = some input.declaration.name)
    (entry : Resolve.cName input.resolved.environment input.declaration.name = .ok input.definition.name)
    (global : Resolve.cName input.resolved.environment name = .ok slot)
    (emitted : declarationStatements input.resolved.environment d first =
      .ok (statements slot input.definition.name)) :
    Assigned input name slot fn first := by
  have inside := List.mem_of_getElem? member
  exact ⟨fun e h => omitted (h.symm ▸ marked), input.definition_eq, init, entry, global,
    ⟨d, inside, named, emitted, EntryCheck.Render.declarationStatements_render emitted⟩,
    in_file inside (named.symm ▸ side) emitted⟩

/-- Register an ordinary initializer with its section, definition and C spelling. -/
theorem registered {input : Closing.Input} {name : Name} {slot : String}
    {index : Nat} {d : Decl .impure}
    (member : input.resolved.localDeclarations.toList[index]? = some d)
    (named : d.name = name)
    (runtime : input.resolved.environment.isMarkedMeta name = false)
    (marked : (Direct.requireFunction (input.resolved.context input.runtime) name).toOption.map
      (·.hasInitAttribute) = some true)
    (init : input.resolved.environment.initFnName? name = some input.declaration.name)
    (entry : Resolve.cName input.resolved.environment input.declaration.name = .ok input.definition.name)
    (global : Resolve.cName input.resolved.environment name = .ok slot)
    (emitted : declarationStatements input.resolved.environment d true =
      .ok (statements slot input.definition.name)) :
    Registered input name slot := by
  exact assigned member named (by simp [primary, runtime]) marked init entry global emitted

/-- Register the initializer that the emitted phase actually calls. -/
theorem selected {input : Closing.Input} {name : Name} {slot : String}
    {index : Nat} {d : Decl .impure}
    (member : input.resolved.localDeclarations.toList[index]? = some d)
    (named : d.name = name)
    (marked : (Direct.requireFunction (input.resolved.context input.runtime) name).toOption.map
      (·.hasInitAttribute) = some true)
    (init : ((if primary input.resolved.environment name then
        input.resolved.environment.builtinInitFnName? name else none) <|>
      input.resolved.environment.initFnName? name) = some input.declaration.name)
    (entry : Resolve.cName input.resolved.environment input.declaration.name = .ok input.definition.name)
    (global : Resolve.cName input.resolved.environment name = .ok slot)
    (emitted : declarationStatements input.resolved.environment d
        (primary input.resolved.environment name) =
      .ok (statements slot input.definition.name)) :
    Selected input name slot := by
  exact assigned member named rfl marked init entry global emitted

end CertiLean.EndToEnd.IOPublication
