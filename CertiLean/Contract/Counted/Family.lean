/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Counted.Prefix

/-!
# Counted families and closure applications before an extra call

The ordinary validator uses a global premise about the primitive relation
to exclude conflicts between primitive and table calls. With extra tables
we can instead check disjointness at the selected families. Their existing
operation checker still checks the name, Clight declaration, signature,
arguments and result type. The counted run still supplies the full call proof.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

namespace BodyFrame

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified : Program.Certificate moduleName declarationNames output resolved runtimeBoundary
    LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : JoinedCallee program runtime} {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {tails joins drops tags scalars closures : Bool} {excluded : List Name}
  {checked : List (Decl .impure)} {gives : Source.Model.ForeignAnswers}
  {codes : Name → Value}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {fieldReads : CertiLean.Runtime.DeleteReads} {ambient : JoinEnv}
  {profile : RouteProfile program runtime ids runtimeHeader primitives}
  {d : LetDecl .impure} {next : Code .impure}
  {frame : BodyFrame certified program runtime ids P primitives functions callee
    pointers cells tails joins drops tags scalars closures excluded checked gives codes good}

/-- Every selected ordinary family is disjoint from the primitive calls
of this profile, including the operations just added to it. -/
def Separate (profile : RouteProfile program runtime ids runtimeHeader primitives) : Prop :=
  ∀ selected, profile.tableCalls = some selected → ∀ kind ∈ selected.1,
    ∀ op args s t v, ¬ primitives.call (kind.name op) args s t v

/-- All ordinary family names are in the standard table list. -/
theorem family_mem (kind : Source.Model.CallFamily) (op : kind.Op) :
    kind.name op ∈ CertiLean.Runtime.Primitives.tableNames :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨kind, kind.mem_kinds, List.mem_map_of_mem (kind.mem_all op)⟩)

/-- It suffices for the new operations to avoid the standard table names
when the original relation has no step at these names. -/
theorem Separate.withTable {Op : Type} {T : Source.Model.CallTable Op}
    {profile : RouteProfile program runtime ids runtimeHeader (primitives.withTable T)}
    (base : ∀ name ∈ CertiLean.Runtime.Primitives.tableNames,
      ∀ args s t v, ¬ primitives.call name args s t v)
    (outside : ∀ op, T.name op ∉ CertiLean.Runtime.Primitives.tableNames) :
    Separate profile := by
  rintro _ _ kind _ op args s t v (old | ⟨extra, same, _⟩)
  · exact base _ (family_mem kind op) args s t v old
  · exact outside extra (same.symm ▸ family_mem kind op)

/-- An ordinary runtime family call can precede a table call even when
neither is a call of the base primitive relation. -/
theorem family (separate : Separate profile)
    (valid : checkFamilyCall profile.tableCalls callee P d RouteWitness.stop = true)
    (actual : Direct.isTailCall callee.directContext (.let d next) = false)
    (value : ContractLine.checkValue excluded checked d.value = true)
    (rest : frame.Runs fieldReads next ambient) :
    frame.Runs fieldReads (.let d next) ambient := by
  cases found : profile.tableCalls with
  | none => rw [found] at valid; cases valid
  | some selected =>
    rw [found] at valid
    obtain ⟨kind, listed, valid⟩ := List.any_eq_true.mp valid
    obtain ⟨op, call, named, symbol, isolated, outside, _, dropped, variables, typed⟩ :=
      kind.checkCall_spec (primitives := Source.Model.prims) kind.resultScalar
        kind.generatedValueType selected.2 (fun _ _ _ _ _ => id) valid
    have absent := separate selected found kind listed op
    rw [← named] at absent
    intro _ _ ready _ _ same _
    refine frame.run.letStep (tails := tails) (drops := drops)
      (.runtimeCall ⟨kind, op⟩ call named symbol isolated outside absent dropped variables
        typed (.return _)) isolated actual value ?_ ?_ (rest ready.letDecl_next same)
    · exact ⟨fun _ _ _ guarded evaluation =>
        CertiLean.Runtime.InPlaceAtWith.letStep guarded frame.safe evaluation,
        fun _ _ _ _ _ _ _ => trivial⟩
    · intro _ _ shape
      rw [call.value_eq] at shape
      cases shape

/-- A closure application uses the caller's `ClosureNodes` proof. This
covers arbitrary stored methods and operand conversions alike. -/
theorem applyStep {fn : FVarId} {args : Array (Arg .impure)}
    (shape : d.value = .fvar fn args)
    (valid : RouteWitness.plainCheck profile callee drops scalars closures (.let d next) = true)
    (rest : frame.Runs fieldReads next ambient) :
    frame.Runs fieldReads (.let d next) ambient := by
  simp only [RouteWitness.plainCheck, shape, Bool.and_eq_true] at valid
  obtain ⟨⟨allowed, headers⟩, taken⟩ := valid
  obtain ⟨⟨headers⟩, _⟩ := Option.isSome_iff_exists.mp headers
  obtain ⟨_, _, _, ⟨header⟩, call, size, object, bounded, arguments, erased⟩ :=
    checkApply_facts headers (fun boxed => by
      obtain ⟨⟨header⟩, _⟩ := Option.isSome_iff_exists.mp boxed
      exact header) taken
  intro _ _ ready _ _ same _
  exact RouteStep.applyWith (primitives := { primitives with call := frame.R })
    (frame.closureNodes allowed) frame.safe frame.keeps frame.run.programInput frame.run.compatibility
    frame.run.withinEntry header call size object bounded arguments erased (rest ready.letDecl_next same)

end BodyFrame

end CertiLean.CompCert.V318.Concrete.Runtime
