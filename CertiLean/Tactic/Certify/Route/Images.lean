/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Covered.Cases
public import CertiLean.Simulation.Concrete.Call.External
public import CertiLean.Simulation.Concrete.Heap.Counted.Cascade
public import CertiLean.Simulation.Concrete.Heap.Module.Boundary
public import CertiLean.Tactic.Certify.Route.Built
public import CertiLean.Tactic.Certify.Route.Submodule
public import CertiLean.Tactic.Certify.Route.TagSwitch

/-! # Counted calls from constructor images

The image boundary gives every constructor block, its count and its scalar area.
This suffices for a held heap even with repeated roots or shared fields. The
counted call proof checks the actual operations on the reference counts.
The conclusion is conditional on a terminating source call, as for the covered
route. At unrestricted switches there is no shape, sharing or tag premise.
For a default arm at entry, the bounded variant keeps only the existing bounds
on boxed tags. Both variants support constructor sharing.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.Simulation.Concrete.Heap

/-- A placed image supplies the entire memory relation, including constructor
scalar bytes. Neither ownership of the roots nor any shape of the input is required. -/
theorem HeapBoundary.imageHeld {ids : ProjectionHeaderClight.Identifiers} {inputs : ImageArguments}
    {initial : Memory.State} {allocation : BlockAllocation} {budget : Nat}
    (boundary : HeapBoundary ids (LocalBlock HeapImage.noLocals) (fun _ => none) budget allocation
      inputs.image.source (inputs.image.target initial).1)
    (scalar : EmbeddedConstructorScalarHeapRelation allocation.embedding inputs.image.source.heap
      (inputs.image.target initial).1)
    (need : RouteNeeds) (codes : Name → Value) (strings : Prop) :
    HeapHeld need codes strings (LocalBlock HeapImage.noLocals) allocation inputs.image.source
      (inputs.image.target initial).1 where
  sourceNext_eq := boundary.relation.sourceNext_eq
  targetNext_eq := boundary.relation.targetNext_eq
  wellFormed := boundary.relation.sourceWellFormed
  avoidsReserved := boundary.relation.avoidsReserved
  reservedValid := by rintro _ ⟨_, _, h⟩; contradiction
  objects := fun a o found => by
    obtain ⟨_, fields, words, bytes, payload, _⟩ :=
      (HeapImage.source_invariant inputs.wellFormed).2 a o found
    have layout := (boundary.relation.constructors a o _ _ _ found payload).layout
    exact
      { valid := layout.validBlock
        counts := boundary.counts.mono (Nat.zero_le _) a o found
        constructor := fun ids _ _ _ eq => (boundary.relation.constructors a o _ _ _ found eq).anyIds ids
        bigNumber := fun _ eq => by rw [payload] at eq; cases eq
        released := fun _ => ⟨.of_cascades (.inl ⟨_, _, _, payload⟩),
          HeldContainer.of_elements_none (by rw [payload]; rfl)⟩
        headers := fun _ _ selected => by
          rw [payload] at selected
          rcases selected with ⟨_, _, _, _, _, eq⟩ | ⟨_, _, _, _, _, eq⟩ | ⟨_, _, _, eq, _⟩ <;>
            cases eq
        closure := fun _ _ _ _ eq => by rw [payload] at eq; cases eq
        tag := fun _ => ⟨layout.validBlock, layout.tagFits, layout.tagRead⟩
        scalars := fun _ _ _ _ eq => scalar a o _ _ _ found eq
        reads := fun _ => ⟨fun _ _ _ eq => (by rw [payload] at eq; cases eq),
          fun _ => ⟨fun _ _ _ _ eq => (by rw [payload] at eq; cases eq),
            fun _ _ eq => (by rw [payload] at eq; cases eq)⟩⟩
        byteArrays := fun _ => by
          rw [payload]
          exact Tactic.Certify.ByteArrayCall.ByteArrayHeld.of_ne nofun
        floatArrays := fun _ => by rw [payload]; exact fun _ _ _ eq => by cases eq
        stringCaps := fun _ _ _ _ _ _ eq => by rw [payload] at eq; cases eq
        stringAreas := fun _ _ _ _ _ _ _ eq => by rw [payload] at eq; cases eq
        writes := fun _ _ _ _ _ eq => by rw [payload] at eq; cases eq
        externals := fun _ _ _ eq => by rw [payload] at eq; cases eq
        cells := fun _ _ _ eq => by rw [payload] at eq; cases eq
        tasks := fun _ _ => by rw [payload]; trivial }

open CertiLean.CompCert.V318.Concrete.Laws

/-- The tag bounds already used in the covered operations at entry.
No field layout or reference-count uniqueness is needed. -/
def ImageTags (inputs : ImageArguments) : Prop :=
  (∀ n, ImageValue.tagged n ∈ inputs.values → n < UInt32.size) ∧
  ∀ o ∈ inputs.image, ∀ n, ImageValue.tagged n ∈ o.objectFields → n < UInt32.size

/-- After binding the arguments, a discriminant is a bounded tagged
value or points to a constructor whose header is present at the boundary. -/
theorem ImageTags.fits {inputs : ImageArguments} {ps : List (Param .impure)}
    {entry : CertiLean.Runtime.State} {primitives : Runtime.Primitives}
    {ids reserved shapes room a m}
    (tags : ImageTags inputs)
    (boundary : HeapBoundary ids reserved shapes room a inputs.image.source m)
    (bound : bindParams (Runtime.model primitives) ps inputs.sources
      (Source.Model.enter inputs.image.source) = some entry) : TagSwitch.Fits entry := by
  intro x v t read found
  cases (ConstructorsTagged.of_imageArguments inputs tags.1 tags.2 bound).locals read with
  | tagged n lt =>
    cases Option.some.inj found
    exact lt
  | heap addr obj lookup fields words bytes payload =>
    have heap := (Runtime.State.heap_next_of_bindParams
      (state := Source.Model.enter inputs.image.source) bound).1
    simp only [Runtime.Value.caseTag?, lookup, Option.map_some, Option.some.injEq] at found
    subst t
    rw [heap] at lookup
    exact (boundary.relation.constructors addr obj _ _ _ lookup payload).layout.tagFits

/-- One image, with the concrete call stack, ownership relation and result
of the ordinary counted image claim, at every table of digits. -/
def ImageCall (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (inputs : ImageArguments) : Prop :=
  ∀ (initial : Memory.State) {budget : Nat},
    1 + budget < 2 ^ 31 →
    ParametersTyped declaration.params.toList inputs.sources →
    ArgumentsCasted program
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection)
      (inputs.image.target initial).1 (function.parameters.map Prod.snd)
      (nonvoidEntries declaration.params.toList (inputs.targets initial)) →
    ∀ digits : DigitTable, ∃ allocation, allocation.digits = digits ∧
      HeapBoundary Program.GeneratedMainInlineHeader.identifiers.projection
        (LocalBlock HeapImage.noLocals) (fun _ => none) budget allocation inputs.image.source
        (inputs.image.target initial).1 ∧
      EmbeddedConstructorScalarHeapRelation allocation.embedding inputs.image.source.heap
        (inputs.image.target initial).1 ∧
      let rt := runtime allocation inputs.image.source.heap
      HeapCallPost program rt
        ((Source.Model.prims.closeCalls P).call declaration.name inputs.sources inputs.image.source)
        function (nonvoidEntries declaration.params.toList (inputs.targets initial))
          (inputs.image.target initial).1 allocation

/-- A counted call on any placed constructor image. The world is chosen from the
placement before the source call, and supports every terminating run of the call. -/
def ImageRuns (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure) : Prop :=
  ∀ inputs, ImageCall program runtime P function declaration inputs

/-- Image calls with tags that fit the source switch check. -/
def TaggedImageRuns (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure) : Prop :=
  ∀ inputs, ImageTags inputs → ImageCall program runtime P function declaration inputs

/-- Transfer the source execution to the counted run, checking tags when
the counted certificate has that restriction. -/
theorem BuiltRuns.imageCall {small : Bool} {need : RouteNeeds} {codes : Name → Value}
    {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {P : List (Decl .impure)} {function : Clight.Function} {d : Decl .impure}
    {code : Code .impure}
    (runs : BuiltRuns need codes (fun _ _ _ => True) program runtime
      ((Source.Model.primsAt small).closeCalls P) function d code)
    (notPrim : d.name ∉ Source.primNames)
    (unique : ∀ e ∈ P, e.name = d.name → e = d)
    (body : d.value = .code code) (inputs : ImageArguments)
    (ok : small = true → TagSwitch.checked true code = true)
    (tags : small = true → ImageTags inputs) : ImageCall program runtime P function d inputs := by
  intro initial budget room typed casted digits
  obtain ⟨first, boundary, related, scalar⟩ :=
    HeapBoundary.of_imageArguments Program.GeneratedMainInlineHeader.identifiers.projection
      inputs initial room
  have boundary := boundary.withDigits digits
  let allocation := first.withDigits digits
  have related : allocation.ArgumentsRelation inputs.sources (inputs.targets initial) :=
    BlockAllocation.ArgumentsRelation.transport (later := allocation) (BlockAllocation.Extends.refl first) related
  refine ⟨allocation, rfl, boundary, scalar, ?_⟩
  dsimp only
  intro final result called continuation isCall
  rcases Source.closedCall_cases (rt := Runtime.model (Source.Model.prims.withPartialApply
      (GlobalInfo.ofDecls P))) (P := P) (prim := Source.Model.prims.call)
      (enter := Source.Model.enter) (leave := Source.Model.leave) called with
    prim | ⟨e, mem, name, body', value, entry, last, bound, ran, rfl⟩
  · exact (Source.Model.Prim.not_of_not_mem notPrim prim).elim
  obtain rfl := unique e mem name
  cases value.symm.trans body
  have bind := (Source.bindParams_withCall
    (rt := Runtime.model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
    (Source.Model.prims.closeCalls P).call _ _ _).trans bound
  obtain ⟨bound', ran'⟩ : bindParams (TagSwitch.model P small) e.params.toList inputs.sources
      (Source.Model.enter inputs.image.source) = some entry ∧
      Exec (TagSwitch.model P small) .empty entry code (.returned result last) := by
    cases small with
    | false => exact ⟨bind, ran⟩
    | true =>
      exact ⟨(TagSwitch.bind _ _ _).trans bind,
        TagSwitch.exec (P := P) ran (ok rfl) (fun _ _ h => nomatch h)
          (fun _ => (tags rfl).fits (primitives := Source.Model.prims.closeCalls P)
            (ps := e.params.toList) boundary bind)⟩
  obtain ⟨v, m, a, _, steps, ext, _, _, _, val, _⟩ :=
    runs inputs.sources _ entry result last typed bound' ran' _ allocation _ _
      ⟨HeapBoundary.imageHeld (inputs := inputs) (initial := initial) boundary scalar need codes _, trivial⟩
      (related.presentEntries (fun param => param.type.isVoid) _)
      casted.transfer function (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one
  obtain ⟨before, returned⟩ := steps.returning_of_callReturn
  refine ⟨v, m, a, before, ?_, ext, val⟩
  rw [ClightSemantics.Continuation.callContinuation_of_isCall isCall]
  exact returned.rebase isCall

/-- Invert the closed call at its unique entry. Run the counted body in the
world of the image, then return to the supplied call continuation. -/
theorem BuiltRuns.images {need : RouteNeeds} {codes : Name → Value}
    {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {P : List (Decl .impure)} {function : Clight.Function} {d : Decl .impure}
    {code : Code .impure}
    (runs : BuiltRuns need codes (fun _ _ _ => True) program runtime
      (Source.Model.prims.closeCalls P) function d code)
    (notPrim : d.name ∉ Source.primNames)
    (unique : ∀ e ∈ P, e.name = d.name → e = d)
    (body : d.value = .code code) : ImageRuns program runtime P function d :=
  fun inputs => BuiltRuns.imageCall (small := false) runs notPrim unique body inputs
    (fun h => nomatch h) (fun h => nomatch h)

/-- Lift the smaller module before restricting switches in the entry body. -/
theorem HeaderRouteModuleCallRefines.imageCall {small : Bool} (need : RouteNeeds) (program : CheckedProgram)
    (d : Decl .impure) (helpers : List (Decl .impure)) (function : Clight.Function)
    (code : Code .impure)
    {asked : List Contract.Entry} {base : MpzGhost → Concrete.Runtime.Interface}
    (claim : HeaderRouteModuleCallRefines need program (d :: helpers) function d code .none small asked)
    (runtime : RouteRuntime program base .none asked)
    (notPrim : d.name ∉ Source.primNames)
    (fresh : d.name ∉ helpers.map (·.name))
    (body : d.value = .code code)
    (P : List (Decl .impure))
    (found : Submodule.lookup P (d :: helpers) = P)
    (ok : Submodule.arities P (d :: helpers) = true)
    (safe : small = true → TagSwitch.checked true code = true) (inputs : ImageArguments)
    (tags : small = true → ImageTags inputs) :
    ImageCall program (fun entry heap =>
      base (MpzGhost.withMalloc entry heap).headed) P function d inputs := by
  have unique : ∀ e ∈ d :: helpers, e.name = d.name → e = d := by
    intro e mem same
    rcases List.mem_cons.mp mem with eq | inside
    · exact eq
    · exact (fresh (List.mem_map.mpr ⟨e, inside, same⟩)).elim
  intro initial budget room typed casted digits
  obtain ⟨a, same, boundary, scalar, post⟩ := BuiltRuns.imageCall (small := small)
    (RouteModuleCallRefinesOver.builtRuns (claim base runtime) (fun _ => .undefined))
    notPrim unique body inputs safe tags initial room typed casted digits
  refine ⟨a, same, boundary, scalar, ?_⟩
  dsimp only
  intro final result ran
  exact post (Submodule.call (Submodule.subset found) ok .none _ _ _ _ _ ran)

/-- Apply the counted proof at an entry distinct from all its helpers and
primitive names. The code is checked against the declaration in the source module. -/
theorem HeaderRouteModuleCallRefines.images (need : RouteNeeds) (program : CheckedProgram)
    (d : Decl .impure) (helpers : List (Decl .impure)) (function : Clight.Function)
    (code : Code .impure)
    {asked : List Contract.Entry} {base : MpzGhost → Concrete.Runtime.Interface}
    (claim : HeaderRouteModuleCallRefines need program (d :: helpers) function d code .none false asked)
    (runtime : RouteRuntime program base .none asked)
    (notPrim : d.name ∉ Source.primNames)
    (fresh : d.name ∉ helpers.map (·.name))
    (body : d.value = .code code)
    (P : List (Decl .impure))
    (found : Submodule.lookup P (d :: helpers) = P)
    (ok : Submodule.arities P (d :: helpers) = true) :
    ImageRuns program (fun entry heap =>
      base (MpzGhost.withMalloc entry heap).headed) P function d :=
  fun inputs => HeaderRouteModuleCallRefines.imageCall (small := false)
    need program d helpers function code claim runtime notPrim fresh body P found ok
    (fun h => nomatch h) inputs (fun h => nomatch h)

/-- Retain only the covered tag bounds in the presence of a default arm. -/
theorem HeaderRouteModuleCallRefines.taggedImages (need : RouteNeeds) (program : CheckedProgram)
    (d : Decl .impure) (helpers : List (Decl .impure)) (function : Clight.Function)
    (code : Code .impure)
    {asked : List Contract.Entry} {base : MpzGhost → Concrete.Runtime.Interface}
    (claim : HeaderRouteModuleCallRefines need program (d :: helpers) function d code .none true asked)
    (runtime : RouteRuntime program base .none asked)
    (notPrim : d.name ∉ Source.primNames)
    (fresh : d.name ∉ helpers.map (·.name))
    (body : d.value = .code code)
    (P : List (Decl .impure))
    (found : Submodule.lookup P (d :: helpers) = P)
    (ok : Submodule.arities P (d :: helpers) = true)
    (safe : TagSwitch.checked true code = true) :
    TaggedImageRuns program (fun entry heap =>
      base (MpzGhost.withMalloc entry heap).headed) P function d :=
  fun inputs tags => HeaderRouteModuleCallRefines.imageCall (small := true)
    need program d helpers function code claim runtime notPrim fresh body P found ok
    (fun _ => safe) inputs (fun _ => tags)

end CertiLean.EndToEnd
