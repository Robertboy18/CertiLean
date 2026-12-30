/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Counted.CheckedTable
public import CertiLean.Simulation.Concrete.Call.Ordinary

/-!
# A direct call of a function declared in another module

Ordinary Lean calls and standard externs have different calling
conventions. The former keep erased arguments and drop only void ones.
The check reads the ordinary global emitted for the actual call, its
signature, and the external declaration at the same identifier. The
source program must contain no body under the imported name.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable

open Lean Lean.Compiler.LCNF CertiLean CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {callee : JoinedCallee program runtime} {P : List (Decl .impure)}
  {decl : LetDecl .impure} {next : Code .impure}
  {Op : Type} {T : Source.Model.CallTable Op} {op : Op}

section Checks

attribute [local instance high] EmitC.Utf8.Name.bytesBEq EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/-- A separate declaration needs a named global with its actual
formal parameters, return type and calling convention. -/
def globalCheck (info : Direct.FunctionInfo) (symbol : String) (t : Clight.CType) : Bool :=
  match Direct.functionGlobal info with
  | .ok (.global n ft) =>
    decide (n = info.cName) && decide (info.cName = symbol) &&
      match ToClight.ofType LP64ClightContext.context ft with
      | .ok ty => clightTypeBEq ty t
      | .error _ => false
  | _ => false

/-- The call must be ordinary, external to this file and free of
local shadowing. A retained erased argument needs the inline box header.
A zero-argument global is a read. -/
def importCheck (T : Source.Model.CallTable Op) (op : Op) (fn : Clight.Fundef)
    (result : Option Name) (callee : JoinedCallee program runtime) (P : List (Decl .impure))
    (decl : LetDecl .impure) (next : Code .impure) (box : Bool) : Bool :=
  match decl.value, fn with
  | .fap n args, .external _ params ret cc =>
    match Direct.requireFunction callee.directContext n, Direct.ofImpureType? decl.type with
    | .ok info, some ty =>
      match info.callMode, ToClight.ofType LP64ClightContext.context ty with
      | .ordinary, .ok tr =>
        info.declarationIsExternal && decide (info.referenceMode = .ordinary) &&
          n == T.name op && !info.signature.params.isEmpty && info.signature.params.size == args.size &&
          globalCheck info (T.symbol op) (.function params ret cc) &&
          clightTypeBEq tr ret &&
          (match result with
            | some scalar => isConstType scalar decl.type
            | none => decide (ty = Surface.CType.leanObjectPointer)) &&
          !Direct.isTailCall callee.directContext (.let decl next) &&
          decide (LP64ClightContext.sourceIdentifier (T.symbol op) ∉
            (callee.lowered.function.parameters ++ callee.lowered.function.variables).map Prod.fst) &&
          P.all (fun d => !(d.name == n)) &&
          decide ((info.signature.params.toList.map fun p => Utf8.Expr.bytesIsVoid p.type) =
            T.dropped op) &&
          (box || (presentBy (T.dropped op) args.toList).all isVariableArgument) &&
          CallArgumentTypes.check callee.directContext (presentBy (T.dropped op) args.toList) params &&
          (args.toList.mapM (Direct.emitArg callee.directContext)).isOk
      | _, _ => false
    | _, _ => false
  | _, _ => false

end Checks

/-- The selected global agrees in spelling and type with the imported symbol. -/
theorem globalCheck_sound {info : Direct.FunctionInfo} {symbol : String} {t : Clight.CType}
    (ok : globalCheck info symbol t = true) :
    info.cName = symbol ∧ ∃ ft, Direct.functionGlobal info = .ok (.global info.cName ft) ∧
      ToClight.ofType LP64ClightContext.context ft = .ok t := by
  unfold globalCheck at ok
  rw [EmitC.Utf8.decEq_eq] at ok
  split at ok
  · rename_i n ft eq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨rfl, same⟩, result⟩ := ok
    split at result
    · rename_i ty h
      exact ⟨same, ft, eq, by rw [h, eq_of_clightTypeBEq _ _ result]⟩
    · cases result
  · cases ok

/-- Read an actual ordinary call from the check. The lookup must refer
to a function declared in this program and absent from the local graph. -/
theorem importCheck_sound {box : Bool} {fn : Clight.Fundef} {result : Option Name}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (member : (LP64ClightContext.sourceIdentifier (T.symbol op), .function fn) ∈
      program.input.definitions)
    (ok : importCheck T op fn result callee P decl next box = true) :
    ∃ c : OrdinaryCallLet program callee.directContext callee.lowered.function decl,
      c.name = T.name op ∧ c.fundef = fn ∧ c.info.declarationIsExternal = true ∧
      c.info.cName = T.symbol op ∧ Direct.isTailCall callee.directContext (.let decl next) = false ∧
      (∀ d ∈ P, d.name ≠ c.name) ∧
      (c.parameters.map fun p => p.type.isVoid) = T.dropped op ∧
      (Arg.erased ∈ nonvoidEntries c.parameters c.arguments.toList → box = true) ∧
      ExternResultType result decl.type := by
  unfold importCheck at ok
  rw [EmitC.Utf8.Name.bytesBEq_eq, EmitC.Utf8.Expr.bytesIsVoid_eq] at ok
  split at ok
  · rename_i n args ext params ret cc shape
    split at ok
    · rename_i info ty found emitted
      split at ok
      · rename_i tr mode translated
        simp only [Bool.and_eq_true] at ok
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨outside, reference⟩, named⟩, many⟩, arity⟩, global⟩, retEq⟩,
          obj⟩, notTail⟩, free⟩, localNames⟩, dropped⟩, variables⟩, types⟩, emits⟩ := ok
        obtain ⟨sym, ft, emittedGlobal, trans⟩ := globalCheck_sound global
        have resultEmission : Direct.ofImpureType decl.type = .ok ty := by
          unfold Direct.ofImpureType
          rw [emitted]
        have drop := of_decide_eq_true dropped
        have kept := (presentEntries_eq_presentBy _ args.toList).trans
          (congrArg (presentBy · args.toList) drop)
        cases emittedArgs : args.toList.mapM (Direct.emitArg callee.directContext) with
        | error _ => rw [emittedArgs] at emits; cases emits
        | ok surfaces =>
          refine ⟨{ name := n, arguments := args, value_eq := shape
                    parameters := info.signature.params.toList
                    identifier := LP64ClightContext.sourceIdentifier (T.symbol op)
                    fundef := .external ext params ret cc, parameterTypes := params
                    resultType := ret, convention := cc, fundefTyped := rfl, member
                    definitionNamesNodup := nodup, identifierAbsent := of_decide_eq_true free
                    argumentTypes := by rw [kept]; exact CallArgumentTypes.of_check _ _ types
                    resultSurfaceType := ty, resultEmission
                    resultTranslation := by rw [translated, eq_of_clightTypeBEq _ _ retEq]
                    info, infoRequired := found, callMode := mode
                    referenceMode := of_decide_eq_true reference, parameters_eq := rfl
                    parametersNonempty := by
                      intro h
                      have sz : info.signature.params.size = 0 := by simpa using congrArg List.length h
                      simp [Array.isEmpty, sz] at many
                    surfaceArguments := surfaces, argumentsEmission := emittedArgs
                    functionSurfaceType := ft, globalEmission := emittedGlobal
                    identifierResolution := by rw [sym]; rfl
                    functionTypeTranslation := trans, parameterCount := beq_iff_eq.mp arity },
                  beq_iff_eq.mp named, rfl, outside, sym, by simpa using notTail, ?_, drop, ?_, ?_⟩
          · intro d hd same
            have no := List.all_eq_true.mp localNames d hd
            change d.name = n at same
            simp [same] at no
          · intro erased
            rcases Bool.or_eq_true_iff.mp variables with boxed | live
            · exact boxed
            rw [← kept] at live
            exact absurd (List.all_eq_true.mp live _ erased) Bool.false_ne_true
          · unfold ExternResultType
            revert obj
            cases result with
            | some scalar => exact eq_of_isConstType
            | none => exact fun h => by rw [resultEmission, of_decide_eq_true h]
      · cases ok
    · cases ok
  · cases ok

end CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable
