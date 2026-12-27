/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.PositiveNumber
public import CertiLean.Simulation.Concrete.Body.Check

/-!
# The checks of a call of the `Array` table and of the exported `Nat` runtime functions

* `Listing program`: a list of definitions, in which the checks look up the C names of the tables that
  a body calls: `program` has each of those that it has at such a name. `Listing.all` has
  all definitions of the program; a C file that a larger program contains is a listing of that
  program, so the kernel evaluates the checks at the file.
* `ArrayCallees program`: the identifiers of the C names of the operations of the `Array` table
  (`Source.Model.ArrayOp`) and the Clight definitions of `program` at them, where it has one;
  `ArrayCallees.ofListing` computes them (`functionAt`, by the numbers of the identifiers) in a
  listing, `ArrayCallees.ofNodup` in every program with distinct definition names.
* `checkExternCall callee P declaration next name arguments identifier definition symbol dropped
  resultScalar`: a Boolean function, evaluated by the kernel and linear in the parameters, the
  arguments and `P`. The `let` is the full application `name arguments` that the emitter calls as
  the standard extern `symbol`, whose dropped parameters are exactly those that `dropped` marks; its
  other arguments are variables of the Clight parameter types of `definition`, the function at
  `identifier`; its result is a `lean_object *`, or the `let` has the scalar type `resultScalar`
  when there is one (`ExternResultType`); no declaration of `P` has its name; and it is not a self
  tail call. `checkExternCall_sound` gives the call (`ErasedExternCallLet`) and these facts.
* `ArrayCallees.checkCall callees callee P declaration next`: the `let` calls the name of an
  operation `op` of the table (`ArrayOp.ofName?`, by the UTF-8 bytes of the names) and passes
  `checkExternCall` at the definition of `callees` at `op`, at `op.symbol`, `op.dropped` and the
  scalar result of `op` (`ArrayOp.resultScalar`).
* `ArrayCallees.checkCall_sound`: a checked `let` before a certified body is certified, by the
  constructor `arrayCall` of `CalleeBodyReadyWith`, at every primitives whose calls are modeled
  extern steps (`Source.Model.Prim`).
* `ArrayOp.generatedValueType`: the result of every step of the table has the generated value type
  of every result type of its operation (`ArrayOp.ResultType`).
* `NatCallOp.checkCall listing callee P declaration next`: the `let` calls the name of an
  operation `op` of the table of the exported `Nat` runtime functions (`Source.Model.NatCallOp`,
  `NatCallOp.ofName?`), `listing` has a function at the identifier of `op.symbol` in the LP64
  context (`functionAt`), and the `let` passes `checkExternCall` at that function, at `op.symbol`,
  with no dropped parameter and a result that emits to `lean_object *`.
* `NatCallOp.generatedValueType`: the result of every step of that table has the generated value
  type of every type that emits to `lean_object *`: a tagged value or the address of a fresh
  `mpz` object.
* `NatCallOp.checkCall_sound`: at every primitives whose calls are modeled extern steps, a
  checked `let` before a certified body is certified, by the constructor `natCall` of
  `CalleeBodyReadyWith`.

The body validator calls `ArrayCallees.checkCall` at its `arrayCall` node when its profile has the
callees (`BodyProfile.arrayCallees`, `BodyProfile.checkArrayCall`), and `NatCallOp.checkCall` there
when its profile has the calls of the `Nat` table (`BodyProfile.natCalls`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- Definitions in which the body validator looks up the C names of the tables of standard externs
that a body calls (`functionAt`). What they have at such a name is a definition of `program`
(`member`), whose definition names are distinct. The list need not have every definition of the
program, and at other names it may have a declaration that another file of the program resolves: the
kernel evaluates the lookups at a C file, also when the program that contains it is a variable. -/
structure Listing (program : CheckedProgram) : Type where
  definitions : List (Clight.Ident × Clight.GlobDef)
  member : ∀ symbol ∈ CertiLean.Runtime.Primitives.tableSymbols, ∀ definition,
    (LP64ClightContext.sourceIdentifier symbol, definition) ∈ definitions →
      (LP64ClightContext.sourceIdentifier symbol, definition) ∈ program.input.definitions
  nodup : (program.input.definitions.map Prod.fst).Nodup

/-- The listing of all definitions of a program with distinct definition names. -/
def Listing.all {program : CheckedProgram}
    (nodup : (program.input.definitions.map Prod.fst).Nodup) : Listing program :=
  ⟨program.input.definitions, fun _ _ _ member => member, nodup⟩

/-- The callees of the `Array` table in `program`: at every operation `op`, the identifier of its
C name `op.symbol` (`resolution`) and the Clight definition of `program` at it, `none` when
`program` defines no function there (`member`). -/
structure ArrayCallees (program : CheckedProgram) : Type where
  identifier : Source.Model.ArrayOp → Clight.Ident
  fundef : Source.Model.ArrayOp → Option Clight.Fundef
  resolution : ∀ op, LP64ClightContext.context.identifier op.symbol = some (identifier op)
  member : ∀ {op definition}, fundef op = some definition →
    (identifier op, .function definition) ∈ program.input.definitions
  definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup

/-- The function that `definitions` define at `identifier`, the identifiers compared by
`Positive.number`; `none` at a variable or at no definition. -/
def functionAt (definitions : List (Clight.Ident × Clight.GlobDef)) (identifier : Clight.Ident) :
    Option Clight.Fundef :=
  match definitions.find? fun entry => entry.1.number == identifier.number with
  | some (_, .function definition) => some definition
  | _ => none

/-- A function that `functionAt` gives at `identifier` is defined there. -/
theorem mem_of_functionAt {definitions : List (Clight.Ident × Clight.GlobDef)}
    {identifier : Clight.Ident} {definition : Clight.Fundef}
    (found : functionAt definitions identifier = some definition) :
    (identifier, .function definition) ∈ definitions := by
  rw [functionAt, Clight.Positive.number_eq_toNat] at found
  split at found
  · rename_i key _ entry
    cases found
    have hit := List.find?_some entry
    have same : key = identifier := Clight.Positive.toNat_injective (beq_iff_eq.mp hit)
    exact same ▸ List.mem_of_find?_eq_some entry
  · cases found

/-- In definitions with distinct names, `functionAt` gives the function defined at `identifier`. -/
theorem functionAt_of_mem {definitions : List (Clight.Ident × Clight.GlobDef)}
    {identifier : Clight.Ident} {definition : Clight.Fundef}
    (nodup : (definitions.map Prod.fst).Nodup)
    (member : (identifier, .function definition) ∈ definitions) :
    functionAt definitions identifier = some definition := by
  induction definitions with
  | nil => cases member
  | cons entry rest inductionHypothesis =>
      rw [List.map_cons, List.nodup_cons] at nodup
      rcases List.mem_cons.mp member with same | inRest
      · subst same
        simp [functionAt]
      · have different : entry.1.toNat ≠ identifier.toNat := fun equal => by
          apply nodup.1
          rw [Clight.Positive.toNat_injective equal]
          exact List.mem_map_of_mem (f := Prod.fst) inRest
        have skip : functionAt (entry :: rest) identifier = functionAt rest identifier := by
          simp [functionAt, Clight.Positive.number_eq_toNat, different]
        rw [skip]
        exact inductionHypothesis nodup.2 inRest

/-- The callees of the `Array` table in a listing of a program: the identifier of each C name in
the LP64 context and the function that the listing has there (`functionAt`). -/
def ArrayCallees.ofListing {program : CheckedProgram} (listing : Listing program) :
    ArrayCallees program where
  identifier op := LP64ClightContext.sourceIdentifier op.symbol
  fundef op := functionAt listing.definitions (LP64ClightContext.sourceIdentifier op.symbol)
  resolution _ := rfl
  member {op _} found := listing.member _ op.symbol_mem_tableSymbols _ (mem_of_functionAt found)
  definitionNamesNodup := listing.nodup

/-- The callees of the `Array` table in a program with distinct definition names: the identifier
of each C name in the LP64 context and the function the program defines there
(`functionAt`). -/
def ArrayCallees.ofNodup (program : CheckedProgram)
    (definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    ArrayCallees program :=
  .ofListing (.all definitionNamesNodup)

/-- The result types of a standard extern at the type `type` of a `let`: the scalar type
`resultScalar` itself when there is one, and a type that emits to `lean_object *` otherwise. -/
def ExternResultType (resultScalar : Option Name) (type : Expr) : Prop :=
  match resultScalar with
  | some scalar => type = .const scalar []
  | none => Direct.ofImpureType type = .ok Surface.CType.leanObjectPointer

/-- The result types of the steps of an operation `op` of the table at the type `type` of a
`let`: the scalar type itself when the steps of `op` return a scalar (`ArrayOp.resultScalar`),
and a type that emits to `lean_object *` otherwise. -/
def _root_.CertiLean.Source.Model.ArrayOp.ResultType (op : Source.Model.ArrayOp)
    (type : Expr) : Prop :=
  ExternResultType op.resultScalar type

/-- The result of every step of an operation of the table has the generated value type of every
result type of the operation (`ArrayOp.ResultType`): an address or a tagged value at a type that
emits to `lean_object *`, a `UInt8` at `UInt8`, a `UInt32` at `UInt32` and a `USize` at
`USize`. -/
theorem _root_.CertiLean.Source.Model.ArrayOp.generatedValueType
    {op : Source.Model.ArrayOp} {arguments state finalState result} {type : Expr}
    (typed : op.ResultType type)
    (step : op.Step arguments state finalState result) : GeneratedValueType result type := by
  have emission : op.resultScalar = none →
      Direct.ofImpureType type = .ok Surface.CType.leanObjectPointer := fun object => by
    unfold Source.Model.ArrayOp.ResultType at typed
    rw [object] at typed
    exact typed
  cases op with
  | mkEmpty | emptyWithCapacity =>
      obtain ⟨_, _, _, _, allocated⟩ := step
      obtain ⟨-, rfl⟩ := Prod.mk.inj allocated
      exact .heap _ _ (emission rfl)
  | replicate =>
      obtain ⟨_, _, _, _, _, _, _, _, allocated, -⟩ := step
      obtain ⟨-, rfl⟩ := Prod.mk.inj allocated
      exact .heap _ _ (emission rfl)
  | push =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact .heap _ _ (emission rfl)
  | size =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact .tagged _ _ (emission rfl)
  | utf8ByteSize =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact .tagged _ _ (emission rfl)
  | decEq =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      have scalar : type = ImpureType.uint8 := typed
      subst scalar
      exact .scalar _
  | utf8Get | internalGet =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      have scalar : type = ImpureType.uint32 := typed
      subst scalar
      exact .scalar _
  | utf8Byte | internalByte =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      have scalar : type = ImpureType.uint8 := typed
      subst scalar
      exact .scalar _
  | decodeChar =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      have scalar : type = ImpureType.uint32 := typed
      subst scalar
      exact .scalar _
  | extract | rawExtract | internalExtract =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, allocated⟩ := step
      obtain ⟨-, rfl⟩ := Prod.mk.inj allocated
      exact .heap _ _ (emission rfl)
  | getBorrowed | ugetBorrowed | getInternal | uget | getBangBorrowed | getBang =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, object, -⟩ := step
      cases result with
      | tagged => exact .tagged _ _ (emission rfl)
      | heap => exact .heap _ _ (emission rfl)
      | scalar => exact (object : False).elim
  | set | uset =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact .heap _ _ (emission rfl)
  | usize =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      have scalar : type = ImpureType.usize := typed
      subst scalar
      exact .scalar _
  | utf8Next | utf8Prev | internalNext =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact .tagged _ _ (emission rfl)
  | posNext =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact .tagged _ _ (emission rfl)
  | atEnd | internalAtEnd =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      have scalar : type = ImpureType.uint8 := typed
      subst scalar
      exact .scalar _
  | length | internalLength =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact .tagged _ _ (emission rfl)
  | rawNextFast =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact .tagged _ _ (emission rfl)
  | pop =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact .heap _ _ (emission rfl)
  | swap =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact .heap _ _ (emission rfl)
  | rawGetFast =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      have scalar : type = ImpureType.uint32 := typed
      subst scalar
      exact .scalar _
  | thunkGet =>
      obtain ⟨_, _, _, _, _, _, _, object, -⟩ := step
      cases result with
      | tagged => exact .tagged _ _ (emission rfl)
      | heap => exact .heap _ _ (emission rfl)
      | scalar => exact (object : False).elim
  | swapIfInBounds =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact .heap _ _ (emission rfl)
  | memcmp | memcmpLt | memcmpCompare =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, rfl⟩ := step
      have scalar : type = ImpureType.uint8 := typed
      subst scalar
      exact .scalar _

/-- `isVariableArgument argument`: the argument is a variable, not `◾`. -/
def isVariableArgument : Arg .impure → Bool
  | .erased => false
  | _ => true

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/-- The operation of the `Array` table named `name`, by the UTF-8 bytes of the names. -/
def _root_.CertiLean.Source.Model.ArrayOp.ofName? (name : Name) :
    Option Source.Model.ArrayOp :=
  Source.Model.ArrayOp.all.find? fun op => op.name == name

/-- The check of a `let` of the full application `name arguments` of a standard extern, followed
by `next`, at the Clight definition `definition` at `identifier`: `definition` has a function
type; the type of the `let` emits to a C type translating to the result type of that definition,
and that type is the scalar type `resultScalar` when there is one and emits to `lean_object *`
otherwise; the emitter calls the name as the standard extern `symbol`, with the result type of
the `let`, whose void or erased parameters are exactly those that `dropped` marks; the call is
not a self tail call; `identifier` is not a parameter or variable of the caller; no declaration
of `P` has the name; the parameter count is the argument count; the arguments at the other
parameters (`presentBy dropped`) are variables with the parameter types of the definition; and
the function type of the emitted call translates to that of the definition. -/
def checkExternCall {program : CheckedProgram} {runtime : Runtime.Interface}
    (callee : JoinedCallee program runtime) (P : List (Decl .impure))
    (declaration : LetDecl .impure) (next : Code .impure) (name : Name)
    (arguments : Array (Arg .impure)) (identifier : Clight.Ident) (definition : Clight.Fundef)
    (symbol : String) (dropped : List Bool) (resultScalar : Option Name) : Bool :=
  match ClightSemantics.fundefType definition with
  | .function parameterTypes resultType convention =>
      match Direct.ofImpureType? declaration.type with
      | some resultSurfaceType =>
          match ToClight.ofType LP64ClightContext.context resultSurfaceType with
          | .ok translated =>
              match Direct.requireFunction callee.directContext name with
              | .ok info =>
                  clightTypeBEq translated resultType &&
                    decide
                      (info.signature.params.toList.map (fun parameter =>
                          EmitC.Utf8.Expr.bytesIsVoid parameter.type ||
                            EmitC.Utf8.Expr.bytesIsErased parameter.type) =
                        dropped) &&
                    (match info.callMode with
                      | .standardExtern cName => decide (cName = symbol)
                      | _ => false) &&
                    !Direct.isTailCall callee.directContext (.let declaration next) &&
                    decide
                      (identifier ∉
                        (callee.lowered.function.parameters ++
                          callee.lowered.function.variables).map Prod.fst) &&
                    P.all (fun d => !(d.name == name)) &&
                    info.signature.params.size == arguments.size &&
                    (match info.resultType with
                      | .ok surfaceType => decide (surfaceType = resultSurfaceType)
                      | .error _ => false) &&
                    (match resultScalar with
                      | some scalar => isConstType scalar declaration.type
                      | none => decide (resultSurfaceType = Surface.CType.leanObjectPointer)) &&
                    (presentBy dropped arguments.toList).all isVariableArgument &&
                    CallArgumentTypes.check callee.directContext
                      (presentBy dropped arguments.toList) parameterTypes &&
                    match arguments.toList.mapM (Direct.emitArg callee.directContext) with
                    | .ok surfaceArguments =>
                        match ToClight.ofType LP64ClightContext.context
                            (Direct.externFunctionType resultSurfaceType
                              (presentBy dropped surfaceArguments)) with
                        | .ok functionType =>
                            clightTypeBEq functionType
                              (.function parameterTypes resultType convention)
                        | .error _ => false
                    | .error _ => false
              | .error _ => false
          | .error _ => false
      | none => false
  | _ => false

/-- The check of a `let` of a call of an operation `op` of the `Array` table, followed by `next`:
the value is the full application of `op.name` (`ArrayOp.ofName?`), which has a Clight definition
in `callees`, and the `let` passes `checkExternCall` at that definition, at the C name
`op.symbol`, at the parameters that `op.dropped` marks (`ArrayOp.dropped`: the erased type
argument of an `Array` extern) and at the scalar result of `op` (`ArrayOp.resultScalar`). -/
def ArrayCallees.checkCall {program : CheckedProgram} {runtime : Runtime.Interface}
    (callees : ArrayCallees program) (callee : JoinedCallee program runtime)
    (P : List (Decl .impure)) (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  match declaration.value with
  | .fap name arguments =>
      match Source.Model.ArrayOp.ofName? name with
      | some op =>
          match callees.fundef op with
          | some definition =>
              checkExternCall callee P declaration next name arguments (callees.identifier op)
                definition op.symbol op.dropped op.resultScalar
          | none => false
      | none => false
  | _ => false

end ByteComparisons

/-- `ArrayOp.ofName?` finds an operation of that name. -/
theorem _root_.CertiLean.Source.Model.ArrayOp.name_of_ofName? {name : Name}
    {op : Source.Model.ArrayOp} (found : Source.Model.ArrayOp.ofName? name = some op) :
    op.name = name := by
  unfold Source.Model.ArrayOp.ofName? at found
  have named := List.find?_some found
  rw [EmitC.Utf8.Name.bytesBEq_eq] at named
  exact beq_iff_eq.mp named

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : JoinedCallee program runtime} {counted : Bool}
  {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {tails drops applies : Bool}

/-- **`checkExternCall` is sound.** A `let` of `name arguments` that passes `checkExternCall` at
a function `definition` of `program` at `identifier`, the identifier of `symbol` in the LP64
context, in a program with distinct definition names, is a call `ErasedExternCallLet` of
`definition` named `name` with the C name `symbol`; it is not a self tail call, no declaration of
`P` has its name, its dropped parameters are those that `dropped` marks, its arguments at the
others are variables, and the type of the `let` is a result type of `resultScalar`. -/
theorem checkExternCall_sound {declaration : LetDecl .impure} {next : Code .impure} {name : Name}
    {arguments : Array (Arg .impure)} {identifier : Clight.Ident} {definition : Clight.Fundef}
    {symbol : String} {dropped : List Bool} {resultScalar : Option Name}
    (valueShape : declaration.value = .fap name arguments)
    (member : (identifier, .function definition) ∈ program.input.definitions)
    (definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (resolution : LP64ClightContext.context.identifier symbol = some identifier)
    (checked :
      checkExternCall callee P declaration next name arguments identifier definition symbol
        dropped resultScalar = true) :
    ∃ call : ErasedExternCallLet program callee.directContext callee.lowered.function declaration,
      call.name = name ∧ call.cName = symbol ∧
        Direct.isTailCall callee.directContext (.let declaration next) = false ∧
        (∀ d ∈ P, d.name ≠ call.name) ∧ call.parameters.map DroppedParameter = dropped ∧
        (∀ argument ∈ presentEntries DroppedParameter call.parameters call.arguments.toList,
          argument ≠ .erased) ∧
        ExternResultType resultScalar declaration.type := by
  unfold checkExternCall at checked
  rw [EmitC.Utf8.Name.bytesBEq_eq, EmitC.Utf8.decEq_eq] at checked
  split at checked
  · rename_i parameterTypes resultType convention fundefTyped
    split at checked
    · rename_i resultSurfaceType emitted
      split at checked
      · rename_i translated translation
        split at checked
        · rename_i info required
          simp only [Bool.and_eq_true] at checked
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨returnTypes, droppedChecked⟩, mode⟩, notTail⟩, absent⟩,
            outside⟩, count⟩, infoResult⟩, objectResult⟩, variables⟩, argumentTypes⟩,
            emission⟩ := checked
          split at mode
          · rename_i cName callMode
            have symbolEq : cName = symbol := of_decide_eq_true mode
            split at infoResult
            · rename_i surfaceType infoResultType
              have same : surfaceType = resultSurfaceType := of_decide_eq_true infoResult
              subst same
              have resultEmission :
                  Direct.ofImpureType declaration.type = .ok surfaceType := by
                unfold Direct.ofImpureType
                rw [emitted]
              have prefixed :
                  info.signature.params.toList.map DroppedParameter = dropped := by
                rw [← of_decide_eq_true droppedChecked]
                refine List.map_congr_left fun parameter _ => ?_
                simp [DroppedParameter, EmitC.Utf8.Expr.bytesIsVoid_eq,
                  EmitC.Utf8.Expr.bytesIsErased_eq]
              have argumentsTail := (presentEntries_eq_presentBy _ arguments.toList).trans
                (congrArg (presentBy · arguments.toList) prefixed)
              split at emission
              · rename_i surfaceArguments argumentsEmission
                have surfaceTail := (presentEntries_eq_presentBy _ surfaceArguments).trans
                  (congrArg (presentBy · surfaceArguments) prefixed)
                split at emission
                · rename_i functionType functionTranslation
                  refine
                    ⟨{ name := name
                       arguments := arguments
                       value_eq := valueShape
                       parameters := info.signature.params.toList
                       identifier := identifier
                       fundef := definition
                       parameterTypes := parameterTypes
                       resultType := resultType
                       convention := convention
                       fundefTyped := fundefTyped
                       member := member
                       definitionNamesNodup := definitionNamesNodup
                       identifierAbsent := of_decide_eq_true absent
                       argumentTypes := by
                         rw [argumentsTail]
                         exact CallArgumentTypes.of_check _ _ argumentTypes
                       resultSurfaceType := surfaceType
                       resultEmission := resultEmission
                       resultTranslation := by
                         rw [translation, eq_of_clightTypeBEq _ _ returnTypes]
                       info := info
                       infoRequired := required
                       cName := cName
                       callMode := callMode
                       parameters_eq := rfl
                       surfaceArguments := surfaceArguments
                       argumentsEmission := argumentsEmission
                       infoResult := infoResultType
                       identifierResolution := by
                         rw [symbolEq]
                         exact resolution
                       functionTypeTranslation := by
                         rw [surfaceTail, functionTranslation,
                           eq_of_clightTypeBEq _ _ emission]
                       parameterCount := beq_iff_eq.mp count },
                      rfl, symbolEq, by simpa using notTail, ?_, prefixed, ?_, ?_⟩
                  · intro d member same
                    have undeclared := List.all_eq_true.mp outside d member
                    simp [same] at undeclared
                  · intro argument member erased
                    rw [argumentsTail] at member
                    have isVariable := List.all_eq_true.mp variables argument member
                    rw [erased] at isVariable
                    cases isVariable
                  · unfold ExternResultType
                    revert objectResult
                    cases resultScalar with
                    | some scalar => exact eq_of_isConstType
                    | none =>
                        exact fun objectResult => by
                          rw [resultEmission, of_decide_eq_true objectResult]
                · cases emission
              · cases emission
            · cases infoResult
          · cases mode
        · cases checked
      · cases checked
    · cases checked
  · cases checked

/-- **`ArrayCallees.checkCall` is sound.** At every primitives whose calls are modeled extern
steps (`externCalls`), a `let` that passes `ArrayCallees.checkCall` before a certified body is
certified by the constructor `arrayCall` of `CalleeBodyReadyWith`: the call is an
`ErasedExternCallLet` of the definition of `callees` at the operation (`checkExternCall_sound`),
the name has no call in the primitives (`ArrayOp.name_not_mem`), and the result of every step of
the operation has the type of the `let` (`ArrayOp.generatedValueType`). -/
theorem ArrayCallees.checkCall_sound (callees : ArrayCallees program)
    {declaration : LetDecl .impure} {next : Code .impure}
    (externCalls :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (checked : callees.checkCall callee P declaration next = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) := by
  unfold ArrayCallees.checkCall at checked
  split at checked
  · rename_i name arguments valueShape
    split at checked
    · rename_i op found
      split at checked
      · rename_i definition defined
        obtain ⟨call, named, symbol, notTail, outside, dropped, variables, typed⟩ :=
          checkExternCall_sound valueShape (callees.member defined) callees.definitionNamesNodup
            (callees.resolution op) checked
        have opName : call.name = op.name :=
          named.trans (Source.Model.ArrayOp.name_of_ofName? found).symm
        exact .arrayCall op call opName symbol notTail outside
          (fun _ _ _ _ called =>
            Source.Model.Prim.not_of_not_mem (opName ▸ Source.Model.ArrayOp.name_not_mem op)
              (externCalls _ _ _ _ _ called))
          dropped variables
          (fun _ _ _ _ step => Source.Model.ArrayOp.generatedValueType typed step) nextReady
      · cases checked
    · cases checked
  · cases checked

end

/-! ## The calls of the exported `Nat` runtime functions -/

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- The operation of the table of the exported `Nat` runtime functions named `name`, by the
UTF-8 bytes of the names. -/
def _root_.CertiLean.Source.Model.NatCallOp.ofName? (name : Name) :
    Option Source.Model.NatCallOp :=
  Source.Model.NatCallOp.all.find? fun op => op.name == name

/-- The check of a `let` of a call of an operation `op` of the table of the exported `Nat`
runtime functions, followed by `next`: the value is the full application of `op.name`
(`NatCallOp.ofName?`), `listing` has a function at the identifier of `op.symbol` in the LP64
context (`functionAt`), and the `let` passes `checkExternCall` at that function, at the C name
`op.symbol`, with no dropped parameter and a result that emits to `lean_object *`. -/
def _root_.CertiLean.Source.Model.NatCallOp.checkCall {program : CheckedProgram}
    (listing : Listing program)
    {runtime : Runtime.Interface} (callee : JoinedCallee program runtime)
    (P : List (Decl .impure)) (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  match declaration.value with
  | .fap name arguments =>
      match Source.Model.NatCallOp.ofName? name with
      | some op =>
          match functionAt listing.definitions
              (LP64ClightContext.sourceIdentifier op.symbol) with
          | some definition =>
              checkExternCall callee P declaration next name arguments
                (LP64ClightContext.sourceIdentifier op.symbol) definition op.symbol
                (List.replicate arguments.size false) none
          | none => false
      | none => false
  | _ => false

end ByteComparisons

/-- `NatCallOp.ofName?` finds an operation of that name. -/
theorem _root_.CertiLean.Source.Model.NatCallOp.name_of_ofName? {name : Name}
    {op : Source.Model.NatCallOp} (found : Source.Model.NatCallOp.ofName? name = some op) :
    op.name = name := by
  unfold Source.Model.NatCallOp.ofName? at found
  have named := List.find?_some found
  rw [EmitC.Utf8.Name.bytesBEq_eq] at named
  exact beq_iff_eq.mp named

/-- The result of every step of an operation of the table has the generated value type of every
type that emits to `lean_object *`: the literal evaluation of a natural number is a tagged value
or the address of a fresh `mpz` object. -/
theorem _root_.CertiLean.Source.Model.NatCallOp.generatedValueType
    {op : Source.Model.NatCallOp} {arguments state finalState result} {type : Expr}
    (emission : Direct.ofImpureType type = .ok Surface.CType.leanObjectPointer)
    (step : op.Step arguments state finalState result) : GeneratedValueType result type := by
  obtain ⟨_, _, _, evaluation⟩ := step
  cases evaluation with
  | natImmediate => exact .tagged _ _ emission
  | natMPZ => exact .heap _ _ emission

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : JoinedCallee program runtime} {counted : Bool}
  {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {tails drops applies : Bool}

/-- **`NatCallOp.checkCall` is sound.** At every primitives whose calls are modeled extern steps
(`externCalls`), a `let` that passes `NatCallOp.checkCall` before a certified body is certified by
the constructor `natCall` of `CalleeBodyReadyWith`: the call is an `ErasedExternCallLet` of the
function of the program at the C name of the operation (`checkExternCall_sound`), it drops no
parameter, its name has no call in the primitives (`NatCallOp.name_not_mem`), and the result of
every step of the operation has the type of the `let` (`NatCallOp.generatedValueType`). -/
theorem _root_.CertiLean.Source.Model.NatCallOp.checkCall_sound (listing : Listing program)
    {declaration : LetDecl .impure} {next : Code .impure}
    (externCalls :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (checked : Source.Model.NatCallOp.checkCall listing callee P declaration next = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) := by
  unfold Source.Model.NatCallOp.checkCall at checked
  split at checked
  · rename_i name arguments valueShape
    split at checked
    · rename_i op found
      split at checked
      · rename_i definition defined
        obtain ⟨call, named, symbol, notTail, outside, dropped, variables, typed⟩ :=
          checkExternCall_sound valueShape
            (listing.member _ op.symbol_mem_tableSymbols _ (mem_of_functionAt defined))
            listing.nodup rfl checked
        have opName : call.name = op.name :=
          named.trans (Source.Model.NatCallOp.name_of_ofName? found).symm
        refine .natCall op call opName symbol notTail outside
          (fun _ _ _ _ called =>
            Source.Model.Prim.not_of_not_mem (opName ▸ Source.Model.NatCallOp.name_not_mem op)
              (externCalls _ _ _ _ _ called))
          (fun parameter member => ?_) variables
          (fun _ _ _ _ step => Source.Model.NatCallOp.generatedValueType typed step) nextReady
        have presentDropped := List.mem_map_of_mem (f := DroppedParameter) member
        rw [dropped] at presentDropped
        exact List.eq_of_mem_replicate presentDropped
      · cases checked
    · cases checked
  · cases checked

end

end CertiLean.CompCert.V318.Concrete.Runtime
