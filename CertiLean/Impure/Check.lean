/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Impure.Fuel
public import CertiLean.Impure.Ready

/-!
# A proof-producing readiness checker

An executable checker for the readiness predicates of `Impure.Ready`. The module gives
`Decidable` instances for the per-construct conditions, among them `LetReady`,
`CasesReady`, `CtorReady`, `StoredScalarType`, `ArgsReady` and `ParamsFresh`, and defines
`CheckScope`, a list-based scope whose `CheckScope.denote` is a `Scope`.
`Scope.extensionality` and the simp lemmas `CheckScope.denote_empty`,
`CheckScope.denote_addVariable`, `CheckScope.denote_addJoin` and
`CheckScope.denote_addParams` show that the list operations agree with those of `Scope`.

`checkCodeWithFuel` walks impure LCNF code and returns either a proof of `CodeReady` in the
denoted scope or a `CheckError` for the first condition that fails. Fuel only bounds the
recursion: when it runs out the checker rejects with `CheckError.outOfFuel`.
`checkDeclWithFuel` adds the signature and parameter conditions of `DeclReady`, `checkDecl`
runs it with `declValueFuel` of the declaration's value plus one, and `validateDecl` is its
Boolean result. `validateDecl_sound` shows that `validateDecl` returning `true` implies
`DeclReady`; this module proves soundness only, not that every ready declaration is
accepted. The tests in `tests/CertiLeanTest/Impure.lean` and
`tests/CertiLeanTest/Passes.lean` run `validateDecl` with `RuntimeLimits.lean64`.
-/

@[expose] public section

namespace CertiLean

open Lean
open Lean.Compiler.LCNF

private def fvarIdDecEq (left right : FVarId) : Decidable (left = right) :=
  match decEq left.name right.name with
  | isTrue h =>
      isTrue <| by
        cases left
        cases right
        simp_all
  | isFalse h =>
      isFalse fun hEq => h (congrArg FVarId.name hEq)

/-- Decidable equality of `FVarId` by the equality of the names (`fvarIdDecEq`), local to this
module. -/
@[no_expose] local instance : DecidableEq FVarId := fvarIdDecEq

private def listMemDecidable [DecidableEq α] (value : α) :
    (values : List α) → Decidable (value ∈ values)
  | [] => isFalse fun h => nomatch h
  | head :: tail =>
      match decEq value head with
      | isTrue h => isTrue <| h ▸ List.Mem.head tail
      | isFalse h =>
          match listMemDecidable value tail with
          | isTrue htail => isTrue <| List.Mem.tail head htail
          | isFalse htail =>
              isFalse fun hmem =>
                match hmem with
                | .head _ => h rfl
                | .tail _ hmem => htail hmem

private instance [DecidableEq α] (value : α) (values : List α) :
    Decidable (value ∈ values) :=
  listMemDecidable value values

private instance (predicate : α → Prop) [DecidablePred predicate]
    (values : List α) : Decidable (Every predicate values) :=
  Every.decidable predicate values

private instance (limits : RuntimeLimits) (info : CtorInfo) :
    Decidable (CtorReady limits info) := by
  unfold CtorReady
  infer_instance

private instance (type : Expr) : Decidable (StoredScalarType type) :=
  if htype : storedScalarType? type = true then
    isTrue (storedScalarType?_eq_true_iff type |>.mp htype)
  else
    isFalse fun hready =>
      htype (storedScalarType?_eq_true_iff type |>.mpr hready)

private instance (type : Expr) : Decidable (BoxingScalarType type) := by
  unfold BoxingScalarType
  infer_instance

private def ConstantType (expected : Name) : Expr → Prop
  | .const candidate [] => candidate = expected
  | .const _ (_ :: _) => False
  | _ => False

private instance (expected : Name) (type : Expr) :
    Decidable (ConstantType expected type) := by
  cases type <;> simp only [ConstantType] <;> try infer_instance
  case const candidate levels =>
    cases levels <;> infer_instance

private theorem ConstantType.eq
    {expected : Name} {type : Expr}
    (recognized : ConstantType expected type) :
    type = .const expected [] := by
  cases type <;> simp_all only [ConstantType]
  case const candidate levels =>
    cases levels <;> simp_all only

private def constantEqDecidable (type : Expr) (expected : Name) :
    Decidable (type = .const expected []) :=
  match (inferInstance : Decidable (ConstantType expected type)) with
  | isTrue recognized => isTrue (ConstantType.eq recognized)
  | isFalse not =>
      isFalse fun equality =>
        not
          (equality ▸
            (show ConstantType expected (.const expected []) from rfl))

private instance (fvarId : FVarId) (params : List (Param .impure)) :
    Decidable (ParamsDistinctFrom fvarId params) := by
  unfold ParamsDistinctFrom
  infer_instance

private instance (alts : Array (Alt .impure)) : Decidable (TagsUnique alts) := by
  unfold TagsUnique
  infer_instance

private instance (globals : GlobalInfo) (alts : Array (Alt .impure)) :
    Decidable (TagsLegal globals alts) := by
  unfold TagsLegal
  infer_instance

private instance (globals : GlobalInfo) (alts : Array (Alt .impure)) :
    Decidable (Tags globals alts) := by
  unfold Tags
  infer_instance

private instance (globals : GlobalInfo) (cases : Cases .impure) :
    Decidable (CasesReady globals cases) := by
  unfold CasesReady
  infer_instance

/-- Finite, executable representation of an impure LCNF scope. -/
structure CheckScope where
  variables : List FVarId := []
  joins : List (FVarId × Nat) := []
  used : List FVarId := []

/-- The `Scope` a `CheckScope` stands for: membership in its three lists. -/
def CheckScope.denote (scope : CheckScope) : Scope where
  variables := fun fvarId => fvarId ∈ scope.variables
  joins := fun fvarId arity => (fvarId, arity) ∈ scope.joins
  used := fun fvarId => fvarId ∈ scope.used

/-- The check scope with three empty lists; it denotes `Scope.empty` (`CheckScope.denote_empty`). -/
def CheckScope.empty : CheckScope := {}

/-- `scope` with `fvarId` prepended to the variables and to the used identifiers; the list form of
`Scope.addVariable`. -/
def CheckScope.addVariable (scope : CheckScope) (fvarId : FVarId) : CheckScope :=
  { scope with
    variables := fvarId :: scope.variables
    used := fvarId :: scope.used }

/-- `scope` with `(fvarId, arity)` prepended to the joins and `fvarId` to the used identifiers; the
list form of `Scope.addJoin`. -/
def CheckScope.addJoin (scope : CheckScope) (fvarId : FVarId)
    (arity : Nat) : CheckScope :=
  { scope with
    joins := (fvarId, arity) :: scope.joins
    used := fvarId :: scope.used }

/-- `scope` with the parameter added as a variable; the list form of `Scope.addParam`. -/
def CheckScope.addParam (scope : CheckScope) (param : Param .impure) : CheckScope :=
  scope.addVariable param.fvarId

/-- `scope` with the parameters added as variables from left to right; the list form of
`Scope.addParams`. -/
def CheckScope.addParams (scope : CheckScope) : List (Param .impure) → CheckScope
  | [] => scope
  | param :: params => (scope.addParam param).addParams params

private instance (scope : CheckScope) (fvarId : FVarId) :
    Decidable (scope.denote.variables fvarId) := by
  change Decidable (fvarId ∈ scope.variables)
  infer_instance

private instance (scope : CheckScope) (fvarId : FVarId) (arity : Nat) :
    Decidable (scope.denote.joins fvarId arity) := by
  change Decidable ((fvarId, arity) ∈ scope.joins)
  infer_instance

private instance (scope : CheckScope) (fvarId : FVarId) :
    Decidable (scope.denote.used fvarId) := by
  change Decidable (fvarId ∈ scope.used)
  infer_instance

private instance (scope : CheckScope) (fvarId : FVarId) :
    Decidable (scope.denote.Fresh fvarId) := by
  unfold Scope.Fresh
  infer_instance

private instance (scope : CheckScope) (arg : Arg .impure) :
    Decidable (ArgReady scope.denote arg) :=
  match arg with
  | .erased => isTrue trivial
  | .fvar fvarId => by
      change Decidable (fvarId ∈ scope.variables)
      exact listMemDecidable fvarId scope.variables
  | .type _ h => nomatch h

private instance (scope : CheckScope) (args : Array (Arg .impure)) :
    Decidable (ArgsReady scope.denote args) := by
  unfold ArgsReady
  infer_instance

private instance (scope : CheckScope) (params : List (Param .impure)) :
    Decidable (ParamsFresh scope.denote params) := by
  unfold ParamsFresh
  infer_instance

private instance (globals : GlobalInfo) (limits : RuntimeLimits)
    (scope : CheckScope) (resultType : Expr) (value : LetValue .impure) :
    Decidable (LetReady globals limits scope.denote resultType value) :=
  match value with
  | .lit literal => by
      cases literal <;> simp only [LetReady, LiteralTypeReady]
      · exact isTrue trivial
      · exact isTrue trivial
      · exact constantEqDecidable resultType ``UInt8
      · exact constantEqDecidable resultType ``UInt16
      · exact constantEqDecidable resultType ``UInt32
      · exact constantEqDecidable resultType ``UInt64
      · exact constantEqDecidable resultType ``USize
  | .erased => isTrue trivial
  | .proj _ _ _ h => nomatch h
  | .const _ _ _ h => nomatch h
  | .fvar _ _ => by simp only [LetReady]; infer_instance
  | .ctor _ _ _ => by simp only [LetReady]; infer_instance
  | .oproj _ _ _ => by simp only [LetReady]; infer_instance
  | .uproj _ _ _ => by simp only [LetReady]; infer_instance
  | .sproj _ _ fvarId _ =>
      match
        (inferInstance :
          Decidable (scope.denote.variables fvarId)),
        (inferInstance : Decidable (StoredScalarType resultType))
      with
      | isTrue hvalue, isTrue htype =>
          isTrue ⟨hvalue, htype⟩
      | isFalse hvalue, _ =>
          isFalse fun hready => hvalue hready.1
      | _, isFalse htype =>
          isFalse fun hready => htype hready.2
  | .fap _ _ _ => by simp only [LetReady]; infer_instance
  | .pap functionName _ _ => by
      simp only [LetReady]
      cases globals.functionArity functionName <;>
        simp only <;> infer_instance
  | .reset _ _ _ => by simp only [LetReady]; infer_instance
  | .reuse _ _ _ _ _ => by simp only [LetReady]; infer_instance
  | .box _ _ _ => by simp only [LetReady]; infer_instance
  | .unbox _ _ => by simp only [LetReady]; infer_instance
  | .isShared _ _ => by simp only [LetReady]; infer_instance

/-- Two scopes are equal when their variable, join and used predicates are pointwise equivalent. -/
theorem Scope.extensionality {left right : Scope}
    (hvariables : ∀ fvarId, left.variables fvarId ↔ right.variables fvarId)
    (hjoins : ∀ fvarId arity, left.joins fvarId arity ↔ right.joins fvarId arity)
    (hused : ∀ fvarId, left.used fvarId ↔ right.used fvarId) :
    left = right := by
  have hvariables' : left.variables = right.variables :=
    funext fun fvarId => propext (hvariables fvarId)
  have hjoins' : left.joins = right.joins :=
    funext fun fvarId => funext fun arity => propext (hjoins fvarId arity)
  have hused' : left.used = right.used :=
    funext fun fvarId => propext (hused fvarId)
  cases left
  cases right
  simp_all

/-- `CheckScope.empty` denotes `Scope.empty`. -/
@[simp]
theorem CheckScope.denote_empty :
    CheckScope.empty.denote = Scope.empty := by
  apply Scope.extensionality <;> simp [CheckScope.denote, CheckScope.empty, Scope.empty]

/-- `CheckScope.addVariable` denotes `Scope.addVariable`. -/
@[simp]
theorem CheckScope.denote_addVariable (scope : CheckScope) (fvarId : FVarId) :
    (scope.addVariable fvarId).denote = scope.denote.addVariable fvarId := by
  apply Scope.extensionality <;>
    simp [CheckScope.denote, CheckScope.addVariable, Scope.addVariable]

/-- `CheckScope.addJoin` denotes `Scope.addJoin`. -/
@[simp]
theorem CheckScope.denote_addJoin (scope : CheckScope) (fvarId : FVarId)
    (arity : Nat) :
    (scope.addJoin fvarId arity).denote =
      scope.denote.addJoin fvarId arity := by
  apply Scope.extensionality <;>
    simp [CheckScope.denote, CheckScope.addJoin, Scope.addJoin, and_comm]

/-- `CheckScope.addParam` denotes `Scope.addParam`. -/
@[simp]
theorem CheckScope.denote_addParam (scope : CheckScope)
    (param : Param .impure) :
    (scope.addParam param).denote = scope.denote.addParam param := by
  simp [CheckScope.addParam, Scope.addParam]

/-- `CheckScope.addParams` denotes `Scope.addParams`. -/
@[simp]
theorem CheckScope.denote_addParams (scope : CheckScope)
    (params : List (Param .impure)) :
    (scope.addParams params).denote = scope.denote.addParams params := by
  induction params generalizing scope with
  | nil => rfl
  | cons param params ih =>
      simp [CheckScope.addParams, Scope.addParams, ih]

/-- The reason the readiness checker rejects: the kind of the condition that failed, or `outOfFuel`
when the fuel ran out. -/
inductive CheckError where
  | outOfFuel
  | invalidLetValue
  | duplicateBinder
  | invalidParameters
  | unknownJoin
  | invalidArguments
  | invalidCases
  | outOfScope
  | invalidTag
  | invalidDecrement
  | invalidSignature

/-- Decide `proposition`: a proof of it, or the error `error` if it is false. -/
def requireProof (error : CheckError) (proposition : Prop)
    [Decidable proposition] : Except CheckError (PLift proposition) :=
  if h : proposition then
    .ok ⟨h⟩
  else
    .error error

/-- Decide `LetReady` of a `let` value in the denoted scope; a failure is
`CheckError.invalidLetValue`. -/
@[no_expose] def checkLetValue (globals : GlobalInfo) (limits : RuntimeLimits)
    (scope : CheckScope) (resultType : Expr) (value : LetValue .impure) :
    Except CheckError
      (PLift (LetReady globals limits scope.denote resultType value)) :=
  requireProof .invalidLetValue _

private def checkAltWithFuel (_fuel : Nat) (globals : GlobalInfo)
    (limits : RuntimeLimits) (scope : CheckScope) (alt : Alt .impure)
    (checkCode :
      (code : Code .impure) →
        Except CheckError (PLift (CodeReady globals limits scope.denote code))) :
    Except CheckError (PLift (AltReady globals limits scope.denote alt)) := do
  match halt : alt with
  | .ctorAlt info code =>
      let ⟨hctor⟩ ← requireProof .invalidTag (CtorReady limits info)
      let ⟨hcode⟩ ← checkCode code
      return ⟨halt.symm ▸ .constructor hctor hcode⟩
  | .default code =>
      let ⟨hcode⟩ ← checkCode code
      return ⟨halt.symm ▸ .default hcode⟩

private def checkAltsWithFuel (fuel : Nat) (globals : GlobalInfo)
    (limits : RuntimeLimits) (scope : CheckScope)
    (checkCode :
      (code : Code .impure) →
        Except CheckError (PLift (CodeReady globals limits scope.denote code))) :
    (alts : List (Alt .impure)) →
      Except CheckError
        (PLift (∀ alt ∈ alts, AltReady globals limits scope.denote alt))
  | [] => .ok ⟨fun _ h => nomatch h⟩
  | alt :: alts => do
      let ⟨hhead⟩ ← checkAltWithFuel fuel globals limits scope alt checkCode
      let ⟨htail⟩ ← checkAltsWithFuel fuel globals limits scope checkCode alts
      return ⟨fun candidate hmem =>
        match List.mem_cons.mp hmem with
        | .inl hEq => hEq ▸ hhead
        | .inr hmem => htail candidate hmem⟩

/--
Proof-producing impure LCNF checker.

Fuel is explicit so the checker itself is total. Any successful result contains
a proof of `CodeReady`; fuel exhaustion can only reject, never certify an
invalid declaration.
-/
@[no_expose] def checkCodeWithFuel : (fuel : Nat) → (globals : GlobalInfo) →
    (limits : RuntimeLimits) → (scope : CheckScope) → (code : Code .impure) →
    Except CheckError (PLift (CodeReady globals limits scope.denote code))
  | 0, _, _, _, _ => .error .outOfFuel
  | fuel + 1, globals, limits, scope, code => do
      match hcode : code with
      | .let decl next =>
          let ⟨hvalue⟩ ←
            checkLetValue globals limits scope decl.type decl.value
          let ⟨hfresh⟩ ← requireProof .duplicateBinder
            (scope.denote.Fresh decl.fvarId)
          let ⟨hnextRaw⟩ ←
            checkCodeWithFuel fuel globals limits
              (scope.addVariable decl.fvarId) next
          have hnext :
              CodeReady globals limits
                (scope.denote.addVariable decl.fvarId) next := by
            simpa only [CheckScope.denote_addVariable] using hnextRaw
          return ⟨hcode.symm ▸ .letDecl hvalue hfresh hnext⟩
      | .jp decl next =>
          let ⟨hjoinFresh⟩ ← requireProof .duplicateBinder
            (scope.denote.Fresh decl.fvarId)
          let ⟨hparamsFresh⟩ ← requireProof .invalidParameters
            (ParamsFresh scope.denote decl.params.toList)
          let ⟨hparamsDistinct⟩ ← requireProof .invalidParameters
            (ParamsDistinctFrom decl.fvarId decl.params.toList)
          let ⟨hbodyRaw⟩ ←
            checkCodeWithFuel fuel globals limits
              (scope.addParams decl.params.toList) decl.value
          have hbody :
              CodeReady globals limits
                (scope.denote.addParams decl.params.toList) decl.value := by
            simpa only [CheckScope.denote_addParams] using hbodyRaw
          let ⟨hnextRaw⟩ ←
            checkCodeWithFuel fuel globals limits
              (scope.addJoin decl.fvarId decl.params.size) next
          have hnext :
              CodeReady globals limits
                (scope.denote.addJoin decl.fvarId decl.params.size) next := by
            simpa only [CheckScope.denote_addJoin] using hnextRaw
          return ⟨hcode.symm ▸
            .joinPoint hjoinFresh hparamsFresh hparamsDistinct hbody hnext⟩
      | .jmp fvarId args =>
          let ⟨hjoin⟩ ← requireProof .unknownJoin
            (scope.denote.joins fvarId args.size)
          let ⟨hargs⟩ ← requireProof .invalidArguments (ArgsReady scope.denote args)
          return ⟨hcode.symm ▸ .jump hjoin hargs⟩
      | .cases caseInfo =>
          let ⟨hdiscr⟩ ← requireProof .outOfScope
            (scope.denote.variables caseInfo.discr)
          let ⟨hcases⟩ ← requireProof .invalidCases (CasesReady globals caseInfo)
          let recurse := fun nested =>
            checkCodeWithFuel fuel globals limits scope nested
          let ⟨halts⟩ ←
            checkAltsWithFuel fuel globals limits scope recurse
              caseInfo.alts.toList
          return ⟨hcode.symm ▸ .cases hdiscr hcases halts⟩
      | .return fvarId =>
          let ⟨hvalue⟩ ← requireProof .outOfScope
            (scope.denote.variables fvarId)
          return ⟨hcode.symm ▸ .return hvalue⟩
      | .unreach _ =>
          return ⟨hcode.symm ▸ .unreachable⟩
      | .oset fvarId index value next =>
          let ⟨hobject⟩ ← requireProof .outOfScope
            (scope.denote.variables fvarId)
          let ⟨hvalue⟩ ← requireProof .invalidArguments
            (ArgReady scope.denote value)
          let ⟨hnext⟩ ← checkCodeWithFuel fuel globals limits scope next
          return ⟨hcode.symm ▸ .objectSet hobject hvalue hnext⟩
      | .uset fvarId index valueId next =>
          let ⟨hobject⟩ ← requireProof .outOfScope
            (scope.denote.variables fvarId)
          let ⟨hvalue⟩ ← requireProof .outOfScope
            (scope.denote.variables valueId)
          let ⟨hnext⟩ ← checkCodeWithFuel fuel globals limits scope next
          return ⟨hcode.symm ▸ .usizeSet hobject hvalue hnext⟩
      | .sset fvarId index offset valueId type next =>
          let ⟨hobject⟩ ← requireProof .outOfScope
            (scope.denote.variables fvarId)
          let ⟨hvalue⟩ ← requireProof .outOfScope
            (scope.denote.variables valueId)
          let ⟨htype⟩ ← requireProof .invalidLetValue
            (StoredScalarType type)
          let ⟨hnext⟩ ← checkCodeWithFuel fuel globals limits scope next
          return ⟨hcode.symm ▸ .scalarSet hobject hvalue htype hnext⟩
      | .setTag fvarId tag next =>
          let ⟨hobject⟩ ← requireProof .outOfScope
            (scope.denote.variables fvarId)
          let ⟨htag⟩ ← requireProof .invalidTag (tag ≤ limits.maxCtorTag)
          let ⟨hnext⟩ ← checkCodeWithFuel fuel globals limits scope next
          return ⟨hcode.symm ▸ .setTag hobject htag hnext⟩
      | .inc fvarId count check persistent next =>
          let ⟨hvalue⟩ ← requireProof .outOfScope
            (scope.denote.variables fvarId)
          let ⟨hnext⟩ ← checkCodeWithFuel fuel globals limits scope next
          return ⟨hcode.symm ▸ .increment hvalue hnext⟩
      | .dec fvarId count check persistent objects next =>
          let ⟨hvalue⟩ ← requireProof .outOfScope
            (scope.denote.variables fvarId)
          let ⟨hcount⟩ ← requireProof .invalidDecrement (count = 1)
          let ⟨hnext⟩ ← checkCodeWithFuel fuel globals limits scope next
          return ⟨hcode.symm ▸ .decrement hvalue hcount hnext⟩
      | .del fvarId next =>
          let ⟨hvalue⟩ ← requireProof .outOfScope
            (scope.denote.variables fvarId)
          let ⟨hnext⟩ ← checkCodeWithFuel fuel globals limits scope next
          return ⟨hcode.symm ▸ .delete hvalue hnext⟩

/--
Checks `DeclReady`: the arity of the declaration in `globals.functionArity` is its parameter count,
its parameters are pairwise distinct (and fresh for the empty scope), and a body (not an `extern`
value) passes `checkCodeWithFuel fuel` in the scope of the parameters. Returns a proof of
`DeclReady` or the first `CheckError`.
-/
@[no_expose] def checkDeclWithFuel (fuel : Nat) (globals : GlobalInfo)
    (limits : RuntimeLimits) (decl : Decl .impure) :
    Except CheckError (PLift (DeclReady globals limits decl)) := do
  let ⟨hsignature⟩ ← requireProof .invalidSignature
    (globals.functionArity decl.name = some decl.params.size)
  let ⟨hparamsRaw⟩ ← requireProof .invalidParameters
    (ParamsFresh CheckScope.empty.denote decl.params.toList)
  have hparams : ParamsFresh Scope.empty decl.params.toList := by
    simpa only [CheckScope.denote_empty] using hparamsRaw
  match hvalue : decl.value with
  | .extern _ =>
      return ⟨{
        signature := hsignature
        paramsFresh := hparams
        body := by simp [DeclValueReady, hvalue]
      }⟩
  | .code code =>
      let scope := CheckScope.empty.addParams decl.params.toList
      let ⟨hcodeRaw⟩ ← checkCodeWithFuel fuel globals limits scope code
      have hscope :
          scope.denote = Scope.empty.addParams decl.params.toList := by
        simp [scope]
      have hcode :
          CodeReady globals limits
            (Scope.empty.addParams decl.params.toList) code := by
        simpa only [hscope] using hcodeRaw
      return ⟨{
        signature := hsignature
        paramsFresh := hparams
        body := by simpa [DeclValueReady, hvalue] using hcode
      }⟩

/-- `checkDeclWithFuel` with the fuel `declValueFuel decl.value + 1`. -/
def checkDecl (globals : GlobalInfo) (limits : RuntimeLimits)
    (decl : Decl .impure) :
    Except CheckError (PLift (DeclReady globals limits decl)) :=
  checkDeclWithFuel (declValueFuel decl.value + 1) globals limits decl

/-- Whether `checkDecl` accepts the declaration. -/
def validateDecl (globals : GlobalInfo) (limits : RuntimeLimits)
    (decl : Decl .impure) : Bool :=
  match checkDecl globals limits decl with
  | .ok _ => true
  | .error _ => false

/-- **Soundness of the checker.** If `validateDecl` returns `true`, the declaration is
`DeclReady`. -/
theorem validateDecl_sound
    (h : validateDecl globals limits decl = true) :
    DeclReady globals limits decl := by
  cases hcheck : checkDecl globals limits decl with
  | error error =>
      simp [validateDecl, hcheck] at h
  | ok certificate =>
      exact certificate.down

end CertiLean
