/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EmitC.Text.Basic

/-!
# Emitted C text of impure let declarations

The C text that the transparent emitter writes for each impure let value, given as plain
string functions over `Direct.Context` and proved equal to the rendered
`Surface.Statement` output. Full applications (`fullApplication?`) cover
standard extern calls, inline extern patterns, argument-free function references and
ordinary calls. Partial applications (`partialApplication?`) allocate a
closure with `lean_alloc_closure` and fill it with `lean_closure_set`. Closure
applications (`closureApplication?`) use the numbered `lean_apply` helpers up
to the context's argument limit and otherwise pass an `_aargs` array to `lean_apply_m`.
Further render theorems handle object, machine-word and scalar projections, boxing,
unboxing, `isShared` and erased values.

`let?` combines these cases with the constructor, reset, reuse and literal
text into the complete string for one let declaration, and `emitLet_text` proves
that every successful `Direct.emitLet` renders exactly that string.
-/

namespace LeanCodegen.EmitC.ConstructorCorrespondence

open Lean

open Lean.Compiler.LCNF

/-- The C text assigning to the binder of `declaration` the call of `function` on the rendered `arguments`. -/
def fullApplication
    (declaration : LetDecl .impure)
    (function : String) (arguments : List Surface.Expr) : String :=
  assignment declaration
    (Correspondence.call function
      (arguments.map Surface.Expr.render))

/-- The C text of the let `declaration` fully applying `functionName` to `arguments`: a call of the C name on the
arguments of non-`void`, non-erased parameters for a standard extern, the expanded pattern for an inline extern, and for
an ordinary function its `functionReference`, called on the arguments of non-`void` parameters when there are any.
`none` if the argument and parameter counts differ or a step fails. -/
def fullApplication?
    (context : Direct.Context)
    (declaration : LetDecl .impure)
    (functionName : Name)
    (arguments : Array (Arg .impure)) : Option String := do
  let info ← resultValue?
    (Direct.requireFunction context functionName)
  let surfaceArguments ← resultValue?
    (Direct.emitArgs context arguments)
  let parameters := info.signature.params.toList
  if parameters.length != surfaceArguments.length then
    none
  else
    match info.callMode with
    | .standardExtern cName => do
        let filtered ← resultValue?
          (Direct.filterArguments
            (fun parameter =>
              parameter.type.isVoid || parameter.type.isErased)
            parameters surfaceArguments)
        let _ ← resultValue? info.resultType
        return fullApplication
          declaration cName filtered
    | .inlineExtern pattern => do
        let some _ :=
          context.inlineExpansion
            functionName pattern surfaceArguments
          | none
        return assignment declaration
          (Lean.expandExternPattern pattern
            (surfaceArguments.map Surface.Expr.render))
    | .ordinary => do
        let reference ←
          functionReference info declaration.type
        if surfaceArguments.isEmpty then
          return assignment declaration reference
        else
          let filtered ← resultValue?
            (Direct.filterArguments
              (fun parameter => parameter.type.isVoid)
              parameters surfaceArguments)
          return fullApplication
            declaration reference filtered

/-- For a standard extern `cName` with matching arity, non-`void` non-erased arguments `filtered` and successful result
type and assignment, the statements of `Direct.emitFullApplication` render as
`fullApplication declaration cName filtered`. -/
theorem emitFullApplication_standardExtern_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {functionName : Name}
    {arguments : Array (Arg .impure)}
    {info : Direct.FunctionInfo}
    {cName : String}
    {surfaceArguments filtered : List Surface.Expr}
    {resultType : Surface.CType}
    {statement : Surface.Statement}
    {statements : List Surface.Statement}
    (hinfo :
      Direct.requireFunction context functionName = .ok info)
    (harguments :
      Direct.emitArgs context arguments = .ok surfaceArguments)
    (harity :
      info.signature.params.toList.length =
        surfaceArguments.length)
    (hmode : info.callMode = .standardExtern cName)
    (hfiltered :
      Direct.filterArguments
          (fun parameter =>
            parameter.type.isVoid || parameter.type.isErased)
          info.signature.params.toList surfaceArguments =
        .ok filtered)
    (hresult : info.resultType = .ok resultType)
    (hassignment :
      Direct.assignment declaration
          (Direct.runtimeCall cName resultType filtered) =
        .ok statement)
    (hemitted :
      Direct.emitFullApplication
          context declaration functionName arguments =
        .ok statements) :
    Surface.Statement.renderAll statements =
      fullApplication declaration cName filtered := by
  simp only [Direct.emitFullApplication,
      EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq, hinfo, harguments,
    harity, bne_self_eq_false, hmode, hfiltered,
    hresult, hassignment, Bind.bind, Pure.pure, Except.bind,
    Except.pure] at hemitted
  injection hemitted with hequal
  rw [← hequal]
  have hassignmentRender := assignment_render hassignment
  simp [Surface.Statement.renderAll, hassignmentRender,
    fullApplication,
    Correspondence.runtimeCall_render]

/-- For an inline extern `pattern` with matching arity and an accepted inline expansion, the statements of
`Direct.emitFullApplication` render as the assignment of `pattern` expanded on the rendered arguments. -/
theorem emitFullApplication_inlineExtern_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {functionName : Name}
    {arguments : Array (Arg .impure)}
    {info : Direct.FunctionInfo}
    {pattern : String}
    {surfaceArguments : List Surface.Expr}
    {certificate :
      Surface.InlineExpansion
        (Lean.expandExternPattern pattern
          (surfaceArguments.map Surface.Expr.render))}
    {statement : Surface.Statement}
    {statements : List Surface.Statement}
    (hinfo :
      Direct.requireFunction context functionName = .ok info)
    (harguments :
      Direct.emitArgs context arguments = .ok surfaceArguments)
    (harity :
      info.signature.params.toList.length =
        surfaceArguments.length)
    (hmode : info.callMode = .inlineExtern pattern)
    (hexpansion :
      context.inlineExpansion functionName pattern surfaceArguments =
        some certificate)
    (hassignment :
      Direct.assignment declaration certificate.expression =
        .ok statement)
    (hemitted :
      Direct.emitFullApplication
          context declaration functionName arguments =
        .ok statements) :
    Surface.Statement.renderAll statements =
      assignment declaration
        (Lean.expandExternPattern pattern
          (surfaceArguments.map Surface.Expr.render)) := by
  simp only [Direct.emitFullApplication, hinfo, harguments,
    harity, bne_self_eq_false, hmode, hexpansion,
    hassignment, Bind.bind, Pure.pure, Except.bind, Except.pure]
    at hemitted
  injection hemitted with hequal
  rw [← hequal]
  have hassignmentRender := assignment_render hassignment
  simp [Surface.Statement.renderAll, hassignmentRender,
    certificate.renders]

/-- For an ordinary function applied to no arguments, `functionReference` gives the rendered emitted `reference`, and
the statements of `Direct.emitFullApplication` render as the assignment of that reference. -/
theorem emitFullApplication_ordinary_empty_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {functionName : Name}
    {arguments : Array (Arg .impure)}
    {info : Direct.FunctionInfo}
    {surfaceArguments : List Surface.Expr}
    {reference : Surface.Expr}
    {statement : Surface.Statement}
    {statements : List Surface.Statement}
    (hinfo :
      Direct.requireFunction context functionName = .ok info)
    (harguments :
      Direct.emitArgs context arguments = .ok surfaceArguments)
    (harity :
      info.signature.params.toList.length =
        surfaceArguments.length)
    (hmode : info.callMode = .ordinary)
    (hreference :
      Direct.leanFunctionReference info declaration.type =
        .ok reference)
    (hempty : surfaceArguments.isEmpty = true)
    (hassignment :
      Direct.assignment declaration reference = .ok statement)
    (hemitted :
      Direct.emitFullApplication
          context declaration functionName arguments =
        .ok statements) :
    functionReference info declaration.type =
      some reference.render ∧
    Surface.Statement.renderAll statements =
      assignment declaration reference.render := by
  constructor
  · exact leanFunctionReference_render hreference
  · simp only [Direct.emitFullApplication,
      EmitC.Utf8.Expr.bytesIsVoid_eq, hinfo, harguments,
      harity, bne_self_eq_false, hmode, hreference,
      hempty, ite_true, hassignment, Bind.bind, Pure.pure,
      Except.bind, Except.pure] at hemitted
    injection hemitted with hequal
    rw [← hequal]
    have hassignmentRender := assignment_render hassignment
    simp [Surface.Statement.renderAll, hassignmentRender]

/-- For an ordinary function applied to nonempty arguments, `functionReference` gives the rendered emitted `reference`,
and the statements of `Direct.emitFullApplication` render as `fullApplication` of it on the non-`void` arguments
`filtered`. -/
theorem emitFullApplication_ordinary_call_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {functionName : Name}
    {arguments : Array (Arg .impure)}
    {info : Direct.FunctionInfo}
    {surfaceArguments filtered : List Surface.Expr}
    {reference : Surface.Expr}
    {resultType : Surface.CType}
    {statement : Surface.Statement}
    {statements : List Surface.Statement}
    (hinfo :
      Direct.requireFunction context functionName = .ok info)
    (harguments :
      Direct.emitArgs context arguments = .ok surfaceArguments)
    (harity :
      info.signature.params.toList.length =
        surfaceArguments.length)
    (hmode : info.callMode = .ordinary)
    (hreference :
      Direct.leanFunctionReference info declaration.type =
        .ok reference)
    (hnonempty : surfaceArguments.isEmpty = false)
    (hfiltered :
      Direct.filterArguments
          (fun parameter => parameter.type.isVoid)
          info.signature.params.toList surfaceArguments =
        .ok filtered)
    (hresult :
      Direct.ofImpureType declaration.type = .ok resultType)
    (hassignment :
      Direct.assignment declaration
          (.call reference filtered resultType) =
        .ok statement)
    (hemitted :
      Direct.emitFullApplication
          context declaration functionName arguments =
        .ok statements) :
    functionReference info declaration.type =
      some reference.render ∧
    Surface.Statement.renderAll statements =
      fullApplication declaration reference.render filtered := by
  constructor
  · exact leanFunctionReference_render hreference
  · simp only [Direct.emitFullApplication,
      EmitC.Utf8.Expr.bytesIsVoid_eq, hinfo, harguments,
      harity, bne_self_eq_false, hmode, hreference,
      hnonempty, hfiltered, hresult, hassignment, Bind.bind,
      Pure.pure, Except.bind, Except.pure] at hemitted
    injection hemitted with hequal
    rw [← hequal]
    have hassignmentRender := assignment_render hassignment
    simp [Surface.Statement.renderAll, hassignmentRender,
      fullApplication, Correspondence.call,
      Surface.Expr.render]

/-- If `Direct.emitFullApplication` succeeds with `statements`, then `fullApplication?` on the same arguments is the
rendering of `statements`. -/
theorem emitFullApplication_text
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {functionName : Name}
    {arguments : Array (Arg .impure)}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitFullApplication
          context declaration functionName arguments =
        .ok statements) :
    fullApplication?
        context declaration functionName arguments =
      some (Surface.Statement.renderAll statements) := by
  cases hinfo :
      Direct.requireFunction context functionName with
  | error error =>
      simp only [Direct.emitFullApplication, hinfo, Bind.bind,
        Except.bind] at hemitted
      cases hemitted
  | ok info =>
      cases harguments :
          Direct.emitArgs context arguments with
      | error error =>
          simp only [Direct.emitFullApplication, hinfo, harguments,
            Bind.bind, Except.bind] at hemitted
          cases hemitted
      | ok surfaceArguments =>
          let parameters := info.signature.params.toList
          by_cases harity :
              info.signature.params.size =
                surfaceArguments.length
          · have harityList :
                parameters.length = surfaceArguments.length := by
              simpa [parameters] using harity
            cases hmode : info.callMode with
            | standardExtern cName =>
                cases hfiltered :
                    Direct.filterArguments
                      (fun parameter =>
                        parameter.type.isVoid ||
                          parameter.type.isErased)
                      parameters surfaceArguments with
                | error error =>
                    simp only [Direct.emitFullApplication,
                        EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq, hinfo,
                      harguments, parameters, harityList,
                      bne_self_eq_false, hmode, hfiltered,
                      Bind.bind,
                      Except.bind]
                      at hemitted
                    cases hemitted
                | ok filtered =>
                    cases hresult : info.resultType with
                    | error error =>
                        simp only [Direct.emitFullApplication,
                            EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq, hinfo,
                          harguments, parameters, harityList,
                          bne_self_eq_false, hmode,
                          hfiltered, hresult,
                          Bind.bind, Except.bind] at hemitted
                        cases hemitted
                    | ok resultType =>
                        cases hassignment :
                            Direct.assignment declaration
                              (Direct.runtimeCall cName resultType
                                filtered) with
                        | error error =>
                            simp only [Direct.emitFullApplication,
                                EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq,
                              hinfo, harguments, parameters, harityList,
                              bne_self_eq_false, hmode,
                              hfiltered, hresult, hassignment,
                              Bind.bind, Pure.pure, Except.bind,
                              Except.pure]
                              at hemitted
                            cases hemitted
                        | ok statement =>
                            have hrender :=
                              emitFullApplication_standardExtern_render
                                hinfo harguments harityList hmode
                                hfiltered hresult hassignment hemitted
                            simp [fullApplication?,
                              resultValue?, hinfo, harguments,
                              parameters, harity, hmode,
                              hfiltered, hresult, hrender]
            | inlineExtern pattern =>
                cases hexpansion :
                    context.inlineExpansion functionName pattern
                      surfaceArguments with
                | none =>
                    simp only [Direct.emitFullApplication, hinfo,
                      harguments, parameters, harityList,
                      bne_self_eq_false, hmode, hexpansion,
                      Bind.bind,
                      Pure.pure, Except.bind, Except.pure]
                      at hemitted
                    cases hemitted
                | some certificate =>
                    cases hassignment :
                        Direct.assignment declaration
                          certificate.expression with
                    | error error =>
                        simp only [Direct.emitFullApplication, hinfo,
                          harguments, parameters, harityList,
                          bne_self_eq_false, hmode,
                          hexpansion, hassignment,
                          Bind.bind, Pure.pure, Except.bind,
                          Except.pure]
                          at hemitted
                        cases hemitted
                    | ok statement =>
                        have hrender :=
                          emitFullApplication_inlineExtern_render
                            hinfo harguments harityList hmode
                            hexpansion hassignment hemitted
                        simp [fullApplication?,
                          resultValue?, hinfo, harguments,
                          harity, hmode,
                          hexpansion, hrender]
            | ordinary =>
                cases hreference :
                    Direct.leanFunctionReference info declaration.type with
                | error error =>
                    simp only [Direct.emitFullApplication, hinfo,
                      harguments, parameters, harityList,
                      bne_self_eq_false, hmode, hreference,
                      Bind.bind,
                      Except.bind]
                      at hemitted
                    cases hemitted
                | ok reference =>
                    have hreferenceRender :=
                      leanFunctionReference_render hreference
                    by_cases hempty :
                        surfaceArguments.isEmpty = true
                    · have hemptyList :
                          surfaceArguments = [] := by
                        simpa using hempty
                      have hparametersEmpty :
                          info.signature.params = #[] := by
                        simpa [hemptyList] using harity
                      cases hassignment :
                          Direct.assignment declaration reference with
                      | error error =>
                          simp only [Direct.emitFullApplication,
                              EmitC.Utf8.Expr.bytesIsVoid_eq, hinfo,
                            harguments, parameters, harityList,
                            bne_self_eq_false, hmode,
                            hreference, hempty, ite_true, hassignment,
                            Bind.bind, Pure.pure, Except.bind,
                            Except.pure]
                            at hemitted
                          cases hemitted
                      | ok statement =>
                          have hrender :=
                            (emitFullApplication_ordinary_empty_render
                              hinfo harguments harityList hmode
                              hreference hempty hassignment
                              hemitted).2
                          simp [fullApplication?,
                            resultValue?, hinfo, harguments,
                            hmode,
                            hreferenceRender, hemptyList,
                            hparametersEmpty, hrender]
                    · have hnonemptyList :
                          surfaceArguments ≠ [] := by
                        simpa using hempty
                      have hnonempty :
                          surfaceArguments.isEmpty = false := by
                        cases h :
                            surfaceArguments.isEmpty <;> simp_all
                      cases hfiltered :
                          Direct.filterArguments
                            (fun parameter =>
                              parameter.type.isVoid)
                            parameters surfaceArguments with
                      | error error =>
                          simp only [Direct.emitFullApplication,
                              EmitC.Utf8.Expr.bytesIsVoid_eq, hinfo,
                            harguments, parameters, harityList,
                            bne_self_eq_false, hmode,
                            hreference, hempty, hfiltered, Bind.bind,
                            Pure.pure, Except.bind, Except.pure]
                            at hemitted
                          cases hemitted
                      | ok filtered =>
                          cases hresult :
                              Direct.ofImpureType declaration.type with
                          | error error =>
                              simp only [Direct.emitFullApplication,
                                  EmitC.Utf8.Expr.bytesIsVoid_eq,
                                hinfo, harguments, parameters,
                                harityList,
                                bne_self_eq_false, hmode,
                                hreference, hempty, hfiltered, hresult,
                                Bind.bind, Pure.pure, Except.bind,
                                Except.pure] at hemitted
                              cases hemitted
                          | ok resultType =>
                              cases hassignment :
                                  Direct.assignment declaration
                                    (.call reference filtered
                                      resultType) with
                              | error error =>
                                  simp only [Direct.emitFullApplication,
                                      EmitC.Utf8.Expr.bytesIsVoid_eq,
                                    hinfo, harguments, parameters,
                                    harityList,
                                    bne_self_eq_false, hmode,
                                    hreference, hempty, hfiltered,
                                    hresult, hassignment, Bind.bind,
                                    Pure.pure, Except.bind, Except.pure] at hemitted
                                  cases hemitted
                              | ok statement =>
                                  have hrender :=
                                    (emitFullApplication_ordinary_call_render
                                      hinfo harguments harityList hmode
                                      hreference hnonempty hfiltered
                                      hresult hassignment hemitted).2
                                  simp [fullApplication?,
                                    resultValue?, hinfo, harguments,
                                    parameters, harity,
                                    hmode, hreferenceRender,
                                    hnonemptyList,
                                    hfiltered, hrender]
          · have harityList :
                parameters.length ≠ surfaceArguments.length := by
              simpa [parameters] using harity
            have harityBoolean :
                (info.signature.params.toList.length !=
                    surfaceArguments.length) = true := by
              simpa using harity
            simp only [Direct.emitFullApplication,
                EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq, hinfo, harguments,
              harityBoolean, ite_true, Bind.bind, Pure.pure,
              Except.bind, Except.pure] at hemitted
            cases hemitted

section LetRender

variable {context : Direct.Context} {declaration : LetDecl .impure} {functionName : Name}
  {arguments : Array (Arg .impure)} {targetType : Surface.CType}
  {applicationStatements statements : List Surface.Statement}

/-- For a let with value `.fap functionName arguments` and a Surface-C type, the statements of `Direct.emitLet` render
as those of `Direct.emitFullApplication`. -/
theorem emitLet_fullApplication_render
    (hvalue : declaration.value = .fap functionName arguments)
    (htype : Direct.ofImpureType declaration.type = .ok targetType)
    (happlication :
      Direct.emitFullApplication context declaration functionName arguments =
        .ok applicationStatements)
    (hemitted : Direct.emitLet context declaration = .ok statements) :
    Surface.Statement.renderAll statements =
      Surface.Statement.renderAll applicationStatements := by
  simp only [Direct.emitLet, htype, hvalue, happlication] at hemitted
  injection hemitted with hequal
  rw [← hequal]

/-- For a let with value `.pap functionName arguments` and a Surface-C type, the statements of `Direct.emitLet` render
as those of `Direct.emitPartialApplication`. -/
theorem emitLet_partialApplication_render
    (hvalue : declaration.value = .pap functionName arguments)
    (htype : Direct.ofImpureType declaration.type = .ok targetType)
    (happlication :
      Direct.emitPartialApplication context declaration functionName arguments =
        .ok applicationStatements)
    (hemitted : Direct.emitLet context declaration = .ok statements) :
    Surface.Statement.renderAll statements =
      Surface.Statement.renderAll applicationStatements := by
  simp only [Direct.emitLet, htype, hvalue, happlication] at hemitted
  injection hemitted with hequal
  rw [← hequal]

end LetRender

/-- The statement calling `lean_closure_set` on the closure `target`, the literal index `entry.2` and the argument
`entry.1`. -/
def emitClosureSetEntry
    (context : Direct.Context) (target : Surface.Expr)
    (entry : Surface.Expr × Nat) :
    Direct.EmitResult Surface.Statement := do
  return Surface.Statement.expression
    (Direct.runtimeCallWithPrototype "lean_closure_set" .void
      Direct.objectSetParameterTypes
      [target, ← Direct.natLiteral context entry.2, entry.1])

/-- The C text of one `lean_closure_set(target, i, a);` line for each rendered argument `a` with index `i` in the
list. -/
def closureSetEntries
    (target : String) : List (Surface.Expr × Nat) → String
  | [] =>
      ""
  | (argument, index) :: entries =>
      Correspondence.call "lean_closure_set"
        [target, toString index, argument.render] ++ ";\n" ++
        closureSetEntries target entries

/-- The C text storing `arguments` into the closure `target` at indices 0, 1, ..., by `closureSetEntries`. -/
def closureSetStatements
    (target : String) (arguments : List Surface.Expr) : String :=
  closureSetEntries target arguments.zipIdx

/-- If `emitClosureSetEntry context target` succeeds on all of `entries` with `statements`, then `statements` render as
`closureSetEntries target.render entries`. -/
theorem closureSetEntries_render
    {context : Direct.Context}
    {target : Surface.Expr}
    {entries : List (Surface.Expr × Nat)}
    {statements : List Surface.Statement}
    (hemitted :
      entries.mapM (emitClosureSetEntry context target) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      closureSetEntries target.render entries := by
  induction entries generalizing statements with
  | nil =>
      simp only [List.mapM_nil, pure, Except.pure] at hemitted
      injection hemitted with hequal
      rw [← hequal]
      simp [Surface.Statement.renderAll,
        closureSetEntries]
  | cons entry entries inductionHypothesis =>
      cases hliteral :
          Direct.natLiteral context entry.2 with
      | error error =>
          simp only [List.mapM_cons, emitClosureSetEntry, hliteral,
            Bind.bind, Except.bind] at hemitted
          change Except.error error = Except.ok statements at hemitted
          cases hemitted
      | ok literal =>
          cases hrest :
              entries.mapM (emitClosureSetEntry context target) with
          | error error =>
              simp only [List.mapM_cons, emitClosureSetEntry,
                hliteral, hrest, Bind.bind, Pure.pure,
                Except.bind, Except.pure] at hemitted
              change Except.error error = Except.ok statements at hemitted
              cases hemitted
          | ok rest =>
              simp only [List.mapM_cons, emitClosureSetEntry,
                hliteral, hrest, Bind.bind, Pure.pure,
                Except.bind, Except.pure] at hemitted
              injection hemitted with hequal
              rw [← hequal]
              have hliteralRender :=
                Correspondence.integerLiteral_render hliteral
              have hrestRender := inductionHypothesis hrest
              simp [Surface.Statement.renderAll,
                closureSetEntries,
                Surface.IntegerSuffix.render, hliteralRender,
                hrestRender, String.append_assoc]

/-- The C text of a partial application: the assignment to the binder of `declaration` of a `lean_alloc_closure` call on
`info.cName` (cast to `void*`), its parameter count and the number of `arguments`, then the `closureSetStatements`
storing `surfaceArguments`. -/
def partialApplication
    (declaration : LetDecl .impure)
    (info : Direct.FunctionInfo)
    (arguments : Array (Arg .impure))
    (surfaceArguments : List Surface.Expr) : String :=
  assignment declaration
      (Correspondence.call "lean_alloc_closure"
        ["(void*)" ++ ("(" ++ info.cName ++ ")"),
          toString info.signature.params.size,
          toString arguments.size]) ++
    closureSetStatements
      (Direct.binderName declaration.binderName)
      surfaceArguments

/-- The `partialApplication` text of the let `declaration` partially applying `functionName` to `arguments`; `none` if
the function lookup or an argument fails. -/
def partialApplication?
    (context : Direct.Context)
    (declaration : LetDecl .impure)
    (functionName : Name)
    (arguments : Array (Arg .impure)) : Option String := do
  let info ← resultValue?
    (Direct.requireFunction context functionName)
  let surfaceArguments ← resultValue?
    (Direct.emitArgs context arguments)
  return partialApplication
    declaration info arguments surfaceArguments

/-- Given successful steps of `Direct.emitPartialApplication` (function, arguments, counts, type, closure setters and
allocation), its statements render as `partialApplication declaration info arguments surfaceArguments`. -/
theorem emitPartialApplication_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {functionName : Name}
    {arguments : Array (Arg .impure)}
    {info : Direct.FunctionInfo}
    {surfaceArguments : List Surface.Expr}
    {function parameterCount argumentCount : Surface.Expr}
    {targetType : Surface.CType}
    {allocationStatement : Surface.Statement}
    {setters statements : List Surface.Statement}
    (hinfo :
      Direct.requireFunction context functionName = .ok info)
    (harguments :
      Direct.emitArgs context arguments = .ok surfaceArguments)
    (hfunction : Direct.functionGlobal info = .ok function)
    (hparameterCount :
      Direct.natLiteral context info.signature.params.size =
        .ok parameterCount)
    (hargumentCount :
      Direct.natLiteral context arguments.size =
        .ok argumentCount)
    (htype :
      Direct.ofImpureType declaration.type = .ok targetType)
    (hsetters :
      surfaceArguments.zipIdx.mapM (fun entry => do
          return Surface.Statement.expression
            (Direct.runtimeCallWithPrototype "lean_closure_set" .void
              Direct.objectSetParameterTypes
              [.local (Direct.binderName declaration.binderName)
                  targetType,
                ← Direct.natLiteral context entry.2, entry.1])) =
        .ok setters)
    (hassignment :
      Direct.assignment declaration
          (Direct.runtimeCallWithPrototype "lean_alloc_closure"
            .leanObjectPointer Direct.allocClosureParameterTypes
            [.cast .voidPointer (.parenthesized function),
              parameterCount, argumentCount]) =
        .ok allocationStatement)
    (hemitted :
      Direct.emitPartialApplication
          context declaration functionName arguments =
        .ok statements) :
    Surface.Statement.renderAll statements =
      partialApplication
        declaration info arguments surfaceArguments := by
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure]
    at hsetters
  simp only [Direct.emitPartialApplication, hinfo, harguments,
    hfunction, hparameterCount, hargumentCount, htype,
    hassignment, Bind.bind, Pure.pure,
    Except.bind, Except.pure]
    at hemitted
  rw [hsetters] at hemitted
  simp only at hemitted
  injection hemitted with hequal
  rw [← hequal]
  have hfunctionRender := functionGlobal_render hfunction
  have hparameterRender :=
    Correspondence.integerLiteral_render hparameterCount
  have hargumentRender :=
    Correspondence.integerLiteral_render hargumentCount
  have hassignmentRender := assignment_render hassignment
  have hsettersRender :=
    closureSetEntries_render
      (show
        surfaceArguments.zipIdx.mapM
            (emitClosureSetEntry context
              (.local (Direct.binderName declaration.binderName)
                targetType)) =
          .ok setters
        from hsetters)
  simp [partialApplication,
    closureSetStatements, Surface.Statement.renderAll,
    hassignmentRender, hsettersRender,
    Surface.Expr.render,
    Surface.CType.render, Surface.CType.voidPointer,
    Surface.IntegerSuffix.render, hfunctionRender,
    hparameterRender, hargumentRender, String.append_assoc]

/-- If `Direct.emitPartialApplication` succeeds with `statements`, then `partialApplication?` on the same arguments is
the rendering of `statements`. -/
theorem emitPartialApplication_text
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {functionName : Name}
    {arguments : Array (Arg .impure)}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitPartialApplication
          context declaration functionName arguments =
        .ok statements) :
    partialApplication?
        context declaration functionName arguments =
      some (Surface.Statement.renderAll statements) := by
  cases hinfo :
      Direct.requireFunction context functionName with
  | error error =>
      simp only [Direct.emitPartialApplication, hinfo, Bind.bind,
        Except.bind] at hemitted
      cases hemitted
  | ok info =>
      cases harguments :
          Direct.emitArgs context arguments with
      | error error =>
          simp only [Direct.emitPartialApplication, hinfo, harguments,
            Bind.bind, Except.bind] at hemitted
          cases hemitted
      | ok surfaceArguments =>
          cases hfunction : Direct.functionGlobal info with
          | error error =>
              simp only [Direct.emitPartialApplication, hinfo,
                harguments, hfunction, Bind.bind, Except.bind]
                at hemitted
              cases hemitted
          | ok function =>
              cases hparameterCount :
                  Direct.natLiteral context
                    info.signature.params.size with
              | error error =>
                  simp only [Direct.emitPartialApplication, hinfo,
                    harguments, hfunction, hparameterCount,
                    Bind.bind, Except.bind] at hemitted
                  cases hemitted
              | ok parameterCount =>
                  cases hargumentCount :
                      Direct.natLiteral context arguments.size with
                  | error error =>
                      simp only [Direct.emitPartialApplication, hinfo,
                        harguments, hfunction, hparameterCount,
                        hargumentCount, Bind.bind, Except.bind]
                        at hemitted
                      cases hemitted
                  | ok argumentCount =>
                      cases htype :
                          Direct.ofImpureType declaration.type with
                      | error error =>
                          simp only [Direct.emitPartialApplication,
                            hinfo, harguments, hfunction,
                            hparameterCount, hargumentCount, htype,
                            Bind.bind, Except.bind] at hemitted
                          cases hemitted
                      | ok targetType =>
                          let target :=
                            Surface.Expr.local
                              (Direct.binderName
                                declaration.binderName)
                              targetType
                          cases hsetters :
                              surfaceArguments.zipIdx.mapM
                                (fun entry => do
                                  return Surface.Statement.expression
                                    (Direct.runtimeCallWithPrototype
                                      "lean_closure_set" .void
                                      Direct.objectSetParameterTypes
                                      [target,
                                        ← Direct.natLiteral
                                          context entry.2,
                                        entry.1])) with
                          | error error =>
                              simp only [target, Bind.bind, Pure.pure,
                                Except.bind, Except.pure] at hsetters
                              simp only [Direct.emitPartialApplication,
                                hinfo, harguments, hfunction,
                                hparameterCount, hargumentCount, htype,
                                hsetters, Bind.bind, Pure.pure,
                                Except.bind, Except.pure] at hemitted
                              cases hemitted
                          | ok setters =>
                              cases hassignment :
                                  Direct.assignment declaration
                                    (Direct.runtimeCallWithPrototype
                                      "lean_alloc_closure"
                                      .leanObjectPointer
                                      Direct.allocClosureParameterTypes
                                      [.cast .voidPointer
                                        (.parenthesized function),
                                        parameterCount,
                                        argumentCount]) with
                              | error error =>
                                  simp only [target, Bind.bind,
                                    Pure.pure, Except.bind,
                                    Except.pure] at hsetters
                                  simp only [Direct.emitPartialApplication,
                                    hinfo, harguments, hfunction,
                                    hparameterCount, hargumentCount,
                                    htype, hsetters,
                                    hassignment, Bind.bind, Pure.pure,
                                    Except.bind, Except.pure] at hemitted
                                  cases hemitted
                              | ok allocationStatement =>
                                  have hrender :=
                                    emitPartialApplication_render
                                      hinfo harguments hfunction
                                      hparameterCount hargumentCount
                                      htype hsetters hassignment
                                      hemitted
                                  simp [partialApplication?,
                                    resultValue?, hinfo, harguments,
                                    hrender]

/-- The C text assigning to the binder of `declaration` the call `lean_apply_n` on `function` and the rendered
`surfaceArguments`, where `n` is the size of `arguments`. -/
def closureApplicationSmall
    (declaration : LetDecl .impure)
    (function : Surface.Expr)
    (arguments : Array (Arg .impure))
    (surfaceArguments : List Surface.Expr) : String :=
  assignment declaration
    (Correspondence.call
      ("lean_apply_" ++ toString arguments.size)
      (function.render :: surfaceArguments.map Surface.Expr.render))

/-- The C text `lean_object* _aargs[] = {...};` declaring the array of the rendered `surfaceArguments`. -/
def closureArgumentArray
    (surfaceArguments : List Surface.Expr) : String :=
  "" ++
    ("lean_object" ++ "*" ++ " " ++ "_aargs" ++ "[]") ++
    (" = " ++
      ("{" ++ String.intercalate ", "
        (surfaceArguments.map Surface.Expr.render) ++ "}") ++ ";") ++
    "\n"

/-- The automatic declaration of the `lean_object *` array `_aargs` initialized with `surfaceArguments` renders as
`closureArgumentArray surfaceArguments`. -/
theorem closureArgumentArray_render
    (surfaceArguments : List Surface.Expr) :
    (Surface.Statement.declare
        .automatic
        (.array .leanObjectPointer none)
        "_aargs"
        (some (.list
          (surfaceArguments.map
            Surface.Initializer.expression)))).render =
      closureArgumentArray surfaceArguments := by
  simp only [Surface.Statement.declare_render,
    Surface.StorageClass.render, Surface.CType.renderDeclaration,
    Surface.CType.leanObjectPointer, Surface.CType.render,
    Surface.Initializer.expressionList_render]
  rfl

/-- The C text of a block declaring the `closureArgumentArray` of `surfaceArguments` and assigning to the binder of
`declaration` the call `lean_apply_m(function, n, _aargs)`, where `n` is the size of `arguments`. -/
def closureApplicationLarge
    (declaration : LetDecl .impure)
    (function : Surface.Expr)
    (arguments : Array (Arg .impure))
    (surfaceArguments : List Surface.Expr) : String :=
  "{\n" ++ closureArgumentArray surfaceArguments ++
    assignment declaration
      (Correspondence.call "lean_apply_m"
        [function.render, toString arguments.size, "_aargs"]) ++
    "}\n"

/-- The C text of the let `declaration` applying the closure `functionId` to `arguments`: `closureApplicationLarge` for
more than `context.closureMaxArgs` arguments, else `closureApplicationSmall`; `none` for no arguments or if a lookup
fails. -/
def closureApplication?
    (context : Direct.Context)
    (declaration : LetDecl .impure)
    (functionId : FVarId)
    (arguments : Array (Arg .impure)) : Option String := do
  if arguments.isEmpty then
    none
  else
    let function ← resultValue? (context.local functionId)
    let surfaceArguments ← resultValue?
      (Direct.emitArgs context arguments)
    if arguments.size > context.closureMaxArgs then
      return closureApplicationLarge
        declaration function arguments surfaceArguments
    else
      return closureApplicationSmall
        declaration function arguments surfaceArguments

/-- For nonempty `arguments` of size at most `context.closureMaxArgs` and successful emission steps, the statements of
`Direct.emitClosureApplication` render as `closureApplicationSmall declaration function arguments surfaceArguments`. -/
theorem emitClosureApplication_small_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {functionId : FVarId}
    {arguments : Array (Arg .impure)}
    {function : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {resultType : Surface.CType}
    {statement : Surface.Statement}
    {statements : List Surface.Statement}
    (hnonempty : arguments.isEmpty = false)
    (hfunction : context.local functionId = .ok function)
    (harguments :
      Direct.emitArgs context arguments = .ok surfaceArguments)
    (hresult :
      Direct.ofImpureType declaration.type = .ok resultType)
    (hsmall : ¬ arguments.size > context.closureMaxArgs)
    (hassignment :
      Direct.assignment declaration
          (Direct.runtimeCall
            ("lean_apply_" ++ toString arguments.size)
            resultType (function :: surfaceArguments)) =
        .ok statement)
    (hemitted :
      Direct.emitClosureApplication
          context declaration functionId arguments =
        .ok statements) :
    Surface.Statement.renderAll statements =
      closureApplicationSmall declaration function
        arguments surfaceArguments := by
  simp only [Direct.emitClosureApplication, hnonempty, ite_false,
    hfunction, harguments, hresult, hsmall, hassignment,
    Bind.bind, Pure.pure, Except.bind, Except.pure] at hemitted
  injection hemitted with hequal
  rw [← hequal]
  have hassignmentRender := assignment_render hassignment
  simp [Surface.Statement.renderAll, hassignmentRender,
    closureApplicationSmall,
    Correspondence.runtimeCall_render]

/-- For nonempty `arguments` of size above `context.closureMaxArgs` and successful emission steps, the statements of
`Direct.emitClosureApplication` render as `closureApplicationLarge declaration function arguments surfaceArguments`. -/
theorem emitClosureApplication_large_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {functionId : FVarId}
    {arguments : Array (Arg .impure)}
    {function : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {resultType : Surface.CType}
    {argumentCount : Surface.Expr}
    {assignmentStatement : Surface.Statement}
    {statements : List Surface.Statement}
    (hnonempty : arguments.isEmpty = false)
    (hfunction : context.local functionId = .ok function)
    (harguments :
      Direct.emitArgs context arguments = .ok surfaceArguments)
    (hresult :
      Direct.ofImpureType declaration.type = .ok resultType)
    (hlarge : arguments.size > context.closureMaxArgs)
    (hargumentCount :
      Direct.natLiteral context arguments.size =
        .ok argumentCount)
    (hassignment :
      Direct.assignment declaration
          (Direct.runtimeCallWithPrototype "lean_apply_m" resultType
            Direct.closureApplicationManyParameterTypes
            [function, argumentCount,
              .local "_aargs"
                (.array .leanObjectPointer none)]) =
        .ok assignmentStatement)
    (hemitted :
      Direct.emitClosureApplication
          context declaration functionId arguments =
        .ok statements) :
    Surface.Statement.renderAll statements =
      closureApplicationLarge declaration function
        arguments surfaceArguments := by
  simp only [Direct.emitClosureApplication, hnonempty,
    hfunction, harguments, hresult, hlarge, ite_eq_left,
    hargumentCount, hassignment, Bind.bind, Pure.pure,
    Except.bind, Except.pure] at hemitted
  injection hemitted with hequal
  rw [← hequal]
  have hargumentCountRender :=
    Correspondence.integerLiteral_render hargumentCount
  have hassignmentRender := assignment_render hassignment
  have hassignmentEmitted :
      assignmentStatement.render =
        assignment declaration
          (Correspondence.call "lean_apply_m"
            [function.render, toString arguments.size,
              "_aargs"]) := by
    simpa [Correspondence.runtimeCall_render,
      Surface.Expr.render, Surface.IntegerSuffix.render,
      hargumentCountRender] using hassignmentRender
  calc
    Surface.Statement.renderAll
        [.block
          [.declare .automatic
              (.array .leanObjectPointer none) "_aargs"
              (some (.list
                (surfaceArguments.map
                  Surface.Initializer.expression))),
            assignmentStatement]] =
      "{\n" ++
        (Surface.Statement.declare .automatic
          (.array .leanObjectPointer none) "_aargs"
          (some (.list
            (surfaceArguments.map
              Surface.Initializer.expression)))).render ++
        assignmentStatement.render ++ "}\n" := by
          simp only [Surface.Statement.renderAll.eq_1,
            Surface.Statement.renderAll.eq_2,
            Surface.Statement.render.eq_5,
            String.append_empty, String.append_assoc]
    _ = closureApplicationLarge declaration function
        arguments surfaceArguments := by
          rw [closureArgumentArray_render, hassignmentEmitted]
          rfl

/-- If `Direct.emitClosureApplication` succeeds with `statements`, then `closureApplication?` on the same arguments is
the rendering of `statements`. -/
theorem emitClosureApplication_text
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {functionId : FVarId}
    {arguments : Array (Arg .impure)}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitClosureApplication
          context declaration functionId arguments =
        .ok statements) :
    closureApplication?
        context declaration functionId arguments =
      some (Surface.Statement.renderAll statements) := by
  cases hempty : arguments.isEmpty with
  | true =>
      simp only [Direct.emitClosureApplication, hempty, ite_true]
        at hemitted
      cases hemitted
  | false =>
      cases hfunction : context.local functionId with
      | error error =>
          simp only [Direct.emitClosureApplication, hempty,
            hfunction, Bind.bind, Except.bind] at hemitted
          cases hemitted
      | ok function =>
          cases harguments :
              Direct.emitArgs context arguments with
          | error error =>
              simp only [Direct.emitClosureApplication, hempty,
                hfunction, harguments, Bind.bind,
                Except.bind] at hemitted
              cases hemitted
          | ok surfaceArguments =>
              cases hresult :
                  Direct.ofImpureType declaration.type with
              | error error =>
                  simp only [Direct.emitClosureApplication, hempty,
                    hfunction, harguments, hresult,
                    Bind.bind, Except.bind] at hemitted
                  cases hemitted
              | ok resultType =>
                  by_cases hlarge :
                      arguments.size > context.closureMaxArgs
                  · cases hargumentCount :
                        Direct.natLiteral context arguments.size with
                    | error error =>
                        simp only [Direct.emitClosureApplication,
                          hempty, hfunction, harguments,
                          hresult, hlarge, ite_eq_left, hargumentCount,
                          Bind.bind, Except.bind] at hemitted
                        cases hemitted
                    | ok argumentCount =>
                        cases hassignment :
                            Direct.assignment declaration
                              (Direct.runtimeCallWithPrototype
                                "lean_apply_m"
                                resultType
                                Direct.closureApplicationManyParameterTypes
                                [function, argumentCount,
                                  .local "_aargs"
                                    (.array
                                      .leanObjectPointer none)]) with
                        | error error =>
                            simp only [Direct.emitClosureApplication,
                              hempty, hfunction, harguments,
                              hresult, hlarge, ite_eq_left, hargumentCount,
                              hassignment, Bind.bind, Pure.pure,
                              Except.bind, Except.pure] at hemitted
                            cases hemitted
                        | ok assignmentStatement =>
                            have hrender :=
                              emitClosureApplication_large_render
                                hempty hfunction harguments hresult
                                hlarge hargumentCount hassignment
                                hemitted
                            simp [closureApplication?,
                              resultValue?, hempty, hfunction,
                              harguments, hlarge, hrender]
                  · cases hassignment :
                        Direct.assignment declaration
                          (Direct.runtimeCall
                            ("lean_apply_" ++
                              toString arguments.size)
                            resultType
                            (function :: surfaceArguments)) with
                    | error error =>
                        simp only [Direct.emitClosureApplication,
                          hempty, ite_false, hfunction, harguments,
                          hresult, hlarge, hassignment,
                          Bind.bind, Pure.pure, Except.bind,
                          Except.pure]
                          at hemitted
                        cases hemitted
                    | ok statement =>
                        have hrender :=
                          emitClosureApplication_small_render
                            hempty hfunction harguments hresult hlarge
                            hassignment hemitted
                        simp [closureApplication?,
                          resultValue?, hempty, hfunction, harguments,
                          hlarge, hrender]

/-- For a let with value `.fvar functionId arguments` and a Surface-C type, the statements of `Direct.emitLet` render as
those of `Direct.emitClosureApplication`. -/
theorem emitLet_closureApplication_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {functionId : FVarId}
    {arguments : Array (Arg .impure)}
    {targetType : Surface.CType}
    {applicationStatements statements : List Surface.Statement}
    (hvalue : declaration.value = .fvar functionId arguments)
    (htype :
      Direct.ofImpureType declaration.type = .ok targetType)
    (happlication :
      Direct.emitClosureApplication
          context declaration functionId arguments =
        .ok applicationStatements)
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    Surface.Statement.renderAll statements =
      Surface.Statement.renderAll applicationStatements := by
  simp only [Direct.emitLet, htype, hvalue, happlication]
    at hemitted
  injection hemitted with hequal
  rw [← hequal]

/-- A let emitted as the one statement of `Direct.assignment declaration value` renders as
`assignment declaration value.render`. -/
private theorem renderAll_eq_assignment
    {declaration : LetDecl .impure}
    {value : Surface.Expr}
    {statement : Surface.Statement}
    {statements : List Surface.Statement}
    (hassignment :
      Direct.assignment declaration value = .ok statement)
    (hemitted :
      (do return [← Direct.assignment declaration value] :
          Direct.EmitResult (List Surface.Statement)) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      assignment declaration value.render := by
  rw [hassignment] at hemitted
  injection hemitted with hequal
  rw [← hequal]
  simp [Surface.Statement.renderAll, assignment_render hassignment]

/-- For a let with value `.oproj index fvarId` and successful emission steps, the statements of `Direct.emitLet` render
as the assignment of `lean_ctor_get` on the rendered object and `index`. -/
theorem emitLet_oproj_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {index : Nat}
    {fvarId : FVarId}
    {targetType : Surface.CType}
    {object indexExpression : Surface.Expr}
    {statement : Surface.Statement}
    {statements : List Surface.Statement}
    (hvalue : declaration.value = .oproj index fvarId)
    (htype :
      Direct.ofImpureType declaration.type = .ok targetType)
    (hobject : context.local fvarId = .ok object)
    (hindex : Direct.natLiteral context index = .ok indexExpression)
    (hassignment :
      Direct.assignment declaration
          (Direct.runtimeCallWithPrototype
            "lean_ctor_get" .leanObjectPointer
            Direct.objectIndexParameterTypes
            [object, indexExpression]) =
        .ok statement)
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    Surface.Statement.renderAll statements =
      assignment declaration
        (Correspondence.call
          "lean_ctor_get" [object.render, toString index]) := by
  simp only [Direct.emitLet, htype, hvalue, hobject, hindex]
    at hemitted
  simpa [Surface.IntegerSuffix.render,
    Correspondence.integerLiteral_render hindex] using
    renderAll_eq_assignment hassignment hemitted

/-- For a let with value `.uproj index fvarId` and successful emission steps, the statements of `Direct.emitLet` render
as the assignment of `lean_ctor_get_usize` on the rendered object and `index`. -/
theorem emitLet_uproj_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {index : Nat}
    {fvarId : FVarId}
    {targetType : Surface.CType}
    {object indexExpression : Surface.Expr}
    {statement : Surface.Statement}
    {statements : List Surface.Statement}
    (hvalue : declaration.value = .uproj index fvarId)
    (htype :
      Direct.ofImpureType declaration.type = .ok targetType)
    (hobject : context.local fvarId = .ok object)
    (hindex : Direct.natLiteral context index = .ok indexExpression)
    (hassignment :
      Direct.assignment declaration
          (Direct.runtimeCallWithPrototype
            "lean_ctor_get_usize" .size
            Direct.objectIndexParameterTypes
            [object, indexExpression]) =
        .ok statement)
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    Surface.Statement.renderAll statements =
      assignment declaration
        (Correspondence.call
          "lean_ctor_get_usize" [object.render, toString index]) := by
  simp only [Direct.emitLet, htype, hvalue, hobject, hindex]
    at hemitted
  simpa [Surface.IntegerSuffix.render,
    Correspondence.integerLiteral_render hindex] using
    renderAll_eq_assignment hassignment hemitted

/-- For a let with value `.sproj wordIndex offset fvarId`, scalar projection `operation` and successful emission steps,
the statements of `Direct.emitLet` render as the assignment of `operation` on the rendered object and
`Correspondence.emittedOffsetExpression wordIndex offset`. -/
theorem emitLet_sproj_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {wordIndex offset : Nat}
    {fvarId : FVarId}
    {targetType : Surface.CType}
    {object offsetExpression : Surface.Expr}
    {operation : String}
    {statement : Surface.Statement}
    {statements : List Surface.Statement}
    (hvalue :
      declaration.value = .sproj wordIndex offset fvarId)
    (htype :
      Direct.ofImpureType declaration.type = .ok targetType)
    (hobject : context.local fvarId = .ok object)
    (hoperation :
      Direct.scalarProjectionName? declaration.type =
        some operation)
    (hoffset :
      Direct.offsetExpression context wordIndex offset =
        .ok offsetExpression)
    (hassignment :
      Direct.assignment declaration
          (Direct.runtimeCallWithPrototype operation targetType
            Direct.objectIndexParameterTypes
            [object, offsetExpression]) =
        .ok statement)
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    Surface.Statement.renderAll statements =
      assignment declaration
        (Correspondence.call operation
          [object.render,
            Correspondence.emittedOffsetExpression
              wordIndex offset]) := by
  simp only [Direct.emitLet, htype, hvalue, hobject,
    hoperation, hoffset] at hemitted
  simpa [Correspondence.offsetExpression_render hoffset] using
    renderAll_eq_assignment hassignment hemitted

/-- For a let with value `.box type fvarId` and successful emission steps, the statements of `Direct.emitLet` render as
the assignment of `Direct.boxOperationName type` on the rendered value. -/
theorem emitLet_box_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {type : Expr}
    {fvarId : FVarId}
    {targetType : Surface.CType}
    {value : Surface.Expr}
    {statement : Surface.Statement}
    {statements : List Surface.Statement}
    (hletValue : declaration.value = .box type fvarId)
    (htype :
      Direct.ofImpureType declaration.type = .ok targetType)
    (hlocal : context.local fvarId = .ok value)
    (hassignment :
      Direct.assignment declaration
          (Direct.runtimeCallWithPrototype
            (Direct.boxOperationName type)
            .leanObjectPointer
            (Direct.boxOperationParameterTypes type)
            [value]) =
        .ok statement)
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    Surface.Statement.renderAll statements =
      assignment declaration
        (Correspondence.call
          (Direct.boxOperationName type) [value.render]) := by
  simp only [Direct.emitLet, htype, hletValue, hlocal] at hemitted
  simpa using renderAll_eq_assignment hassignment hemitted

/-- For a let with value `.unbox fvarId` and successful emission steps, the statements of `Direct.emitLet` render as the
assignment of `Direct.unboxOperationName declaration.type` on the rendered value. -/
theorem emitLet_unbox_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {fvarId : FVarId}
    {targetType : Surface.CType}
    {value : Surface.Expr}
    {statement : Surface.Statement}
    {statements : List Surface.Statement}
    (hletValue : declaration.value = .unbox fvarId)
    (htype :
      Direct.ofImpureType declaration.type = .ok targetType)
    (hlocal : context.local fvarId = .ok value)
    (hassignment :
      Direct.assignment declaration
          (Direct.runtimeCallWithPrototype
            (Direct.unboxOperationName declaration.type)
            (Direct.unboxOperationResultType declaration.type)
            Direct.objectParameterTypes
            [value]) =
        .ok statement)
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    Surface.Statement.renderAll statements =
      assignment declaration
        (Correspondence.call
          (Direct.unboxOperationName declaration.type)
          [value.render]) := by
  simp only [Direct.emitLet, htype, hletValue, hlocal] at hemitted
  simpa using renderAll_eq_assignment hassignment hemitted

/-- For a let with value `.isShared fvarId` and successful emission steps, the statements of `Direct.emitLet` render as
the assignment of `!lean_is_exclusive(x)` for the rendered value `x`. -/
theorem emitLet_isShared_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {fvarId : FVarId}
    {targetType : Surface.CType}
    {value : Surface.Expr}
    {statement : Surface.Statement}
    {statements : List Surface.Statement}
    (hletValue : declaration.value = .isShared fvarId)
    (htype :
      Direct.ofImpureType declaration.type = .ok targetType)
    (hlocal : context.local fvarId = .ok value)
    (hassignment :
      Direct.assignment declaration
          (.unary .logicalNot
            (Direct.runtimeCallWithPrototype
              "lean_is_exclusive" .bool
              Direct.objectParameterTypes [value])
            (.int .signed)) =
        .ok statement)
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    Surface.Statement.renderAll statements =
      assignment declaration
        ("!" ++ Correspondence.call
          "lean_is_exclusive" [value.render]) := by
  simp only [Direct.emitLet, htype, hletValue, hlocal] at hemitted
  simpa [Surface.Expr.render, Surface.UnaryOperation.render] using
    renderAll_eq_assignment hassignment hemitted

/-- For a let with value `.erased` and successful emission steps, the statements of `Direct.emitLet` render as the
assignment of `zeroObject`. -/
theorem emitLet_erased_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {zero : Surface.Expr}
    {statement : Surface.Statement}
    {statements : List Surface.Statement}
    (hvalue : declaration.value = .erased)
    {targetType : Surface.CType}
    (htype :
      Direct.ofImpureType declaration.type = .ok targetType)
    (hzero : Direct.zeroObject context = .ok zero)
    (hassignment :
      Direct.assignment declaration zero = .ok statement)
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    Surface.Statement.renderAll statements =
      assignment declaration zeroObject := by
  simp only [Direct.emitLet, htype, hvalue, hzero] at hemitted
  simpa [zeroObject_render hzero] using
    renderAll_eq_assignment hassignment hemitted

/-- The C text of the let `declaration`, by cases on its value (constructor, reset, reuse, projections, full, partial
and closure applications, boxing, unboxing, `isShared`, literal, erased); `none` if its type has no Surface-C type or a
step fails. -/
def let?
    (context : Direct.Context)
    (declaration : LetDecl .impure) : Option String := do
  let _ ← resultValue?
    (Direct.ofImpureType declaration.type)
  match declaration.value with
  | .ctor info arguments => do
      let surfaceArguments ← resultValue?
        (Direct.emitArgs context arguments)
      if info.size = 0 && info.usize = 0 && info.ssize = 0 then
        return assignment declaration
          (Correspondence.call
            "lean_box" [toString info.cidx])
      else
        return assignment declaration
            (ctorAllocation info) ++
          ctorSetStatements
            (Direct.binderName declaration.binderName)
            surfaceArguments
  | .reset objectFields fvarId => do
      let object ← resultValue? (context.local fvarId)
      return emittedReset declaration object.render objectFields
  | .reuse fvarId info updateHeader arguments => do
      let object ← resultValue? (context.local fvarId)
      let surfaceArguments ← resultValue?
        (Direct.emitArgs context arguments)
      return emittedReuse declaration object.render info
        updateHeader surfaceArguments
  | .oproj index fvarId => do
      let object ← resultValue? (context.local fvarId)
      return assignment declaration
        (Correspondence.call
          "lean_ctor_get" [object.render, toString index])
  | .uproj index fvarId => do
      let object ← resultValue? (context.local fvarId)
      return assignment declaration
        (Correspondence.call
          "lean_ctor_get_usize" [object.render, toString index])
  | .sproj wordIndex offset fvarId => do
      let object ← resultValue? (context.local fvarId)
      let operation ←
        Direct.scalarProjectionName? declaration.type
      return assignment declaration
        (Correspondence.call operation
          [object.render,
            Correspondence.emittedOffsetExpression
              wordIndex offset])
  | .fap functionName arguments =>
      fullApplication?
        context declaration functionName arguments
  | .pap functionName arguments =>
      partialApplication?
        context declaration functionName arguments
  | .fvar fvarId arguments =>
      closureApplication?
        context declaration fvarId arguments
  | .box type fvarId => do
      let value ← resultValue? (context.local fvarId)
      return assignment declaration
        (Correspondence.call
          (Direct.boxOperationName type) [value.render])
  | .unbox fvarId => do
      let value ← resultValue? (context.local fvarId)
      return assignment declaration
        (Correspondence.call
          (Direct.unboxOperationName declaration.type)
          [value.render])
  | .isShared fvarId => do
      let value ← resultValue? (context.local fvarId)
      return assignment declaration
        ("!" ++ Correspondence.call
          "lean_is_exclusive" [value.render])
  | .lit literal =>
      some <| assignment declaration
        (literalValue literal)
  | .erased =>
      some <| assignment declaration zeroObject

/-- If `Direct.emitLet context declaration` succeeds with `statements`, then `let? context declaration` is the rendering
of `statements`. -/
theorem emitLet_text
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    let? context declaration =
      some (Surface.Statement.renderAll statements) := by
  cases htype :
      Direct.ofImpureType declaration.type with
  | error error =>
      simp only [Direct.emitLet, htype, Bind.bind, Except.bind]
        at hemitted
      cases hemitted
  | ok targetType =>
      cases hvalue : declaration.value with
      | lit literal =>
          have hrender :=
            emitLet_literal_render hvalue hemitted
          simp [let?, resultValue?, htype, hvalue, hrender]
      | erased =>
          cases hzero : Direct.zeroObject context with
          | error error =>
              simp only [Direct.emitLet, htype, hvalue, hzero,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok zero =>
              cases hassignment :
                  Direct.assignment declaration zero with
              | error error =>
                  simp only [Direct.emitLet, htype, hvalue, hzero,
                    hassignment, Bind.bind, Except.bind] at hemitted
                  cases hemitted
              | ok statement =>
                  have hrender :=
                    emitLet_erased_render hvalue htype hzero
                      hassignment hemitted
                  simp [let?, resultValue?, htype, hvalue,
                    hrender]
      | proj _ _ _ purity =>
          cases purity
      | const _ _ _ purity =>
          cases purity
      | fvar functionId arguments =>
          cases happlication :
              Direct.emitClosureApplication
                context declaration functionId arguments with
          | error error =>
              simp only [Direct.emitLet, htype, hvalue, happlication,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok applicationStatements =>
              have houter :=
                emitLet_closureApplication_render hvalue htype
                  happlication hemitted
              have hproduction :=
                emitClosureApplication_text happlication
              simpa [let?, resultValue?, htype, hvalue,
                houter] using hproduction
      | ctor info arguments =>
          cases harguments :
              Direct.emitArgs context arguments with
          | error error =>
              simp only [Direct.emitLet, htype, hvalue, harguments,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok surfaceArguments =>
              by_cases hscalar :
                  info.size = 0 &&
                    info.usize = 0 &&
                    info.ssize = 0
              · cases htag :
                    Direct.natLiteral context info.cidx with
                | error error =>
                    simp only [Direct.emitLet, htype, hvalue,
                      harguments, hscalar, ite_true, htag,
                      Bind.bind, Except.bind] at hemitted
                    cases hemitted
                | ok tag =>
                    cases hassignment :
                        Direct.assignment declaration
                          (Direct.boxCall tag) with
                    | error error =>
                        simp only [Direct.emitLet, htype, hvalue,
                          harguments, hscalar, ite_true, htag,
                          hassignment, Bind.bind, Pure.pure,
                          Except.bind, Except.pure] at hemitted
                        cases hemitted
                    | ok statement =>
                        have hrender :=
                          emitLet_ctor_scalar_render hvalue htype
                            harguments hscalar htag hassignment
                            hemitted
                        simp [let?, resultValue?, htype,
                          hvalue, harguments, hscalar, hrender]
              · cases hallocation :
                    Direct.ctorAllocation context info with
                | error error =>
                    simp only [Direct.emitLet, htype, hvalue,
                      harguments, hscalar, Bool.false_eq_true,
                      ite_false, hallocation, Bind.bind, Except.bind]
                      at hemitted
                    cases hemitted
                | ok allocation =>
                    cases hassignment :
                        Direct.assignment declaration allocation with
                    | error error =>
                        simp only [Direct.emitLet, htype, hvalue,
                          harguments, hscalar, Bool.false_eq_true,
                          ite_false, hallocation, hassignment,
                          Bind.bind, Except.bind] at hemitted
                        cases hemitted
                    | ok allocationStatement =>
                        cases hsetters :
                            Direct.ctorSetStatements context
                              (.local
                                (Direct.binderName
                                  declaration.binderName)
                                targetType)
                              surfaceArguments with
                        | error error =>
                            simp only [Direct.emitLet, htype, hvalue,
                              harguments, hscalar,
                              Bool.false_eq_true, ite_false,
                              hallocation, hassignment, hsetters,
                              Bind.bind, Pure.pure, Except.bind,
                              Except.pure] at hemitted
                            cases hemitted
                        | ok setters =>
                            have hrender :=
                              emitLet_ctor_reference_render hvalue
                                htype harguments hscalar hallocation
                                hassignment hsetters hemitted
                            simp [let?, resultValue?, htype,
                              hvalue, harguments, hscalar, hrender]
      | oproj index fvarId =>
          cases hobject : context.local fvarId with
          | error error =>
              simp only [Direct.emitLet, htype, hvalue, hobject,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok object =>
              cases hindex :
                  Direct.natLiteral context index with
              | error error =>
                  simp only [Direct.emitLet, htype, hvalue, hobject,
                    hindex, Bind.bind, Except.bind] at hemitted
                  cases hemitted
              | ok indexExpression =>
                  cases hassignment :
                      Direct.assignment declaration
                        (Direct.runtimeCallWithPrototype
                          "lean_ctor_get" .leanObjectPointer
                          Direct.objectIndexParameterTypes
                          [object, indexExpression]) with
                  | error error =>
                      simp only [Direct.emitLet, htype, hvalue,
                        hobject, hindex, hassignment, Bind.bind,
                        Except.bind] at hemitted
                      cases hemitted
                  | ok statement =>
                      have hrender :=
                        emitLet_oproj_render hvalue htype hobject
                          hindex hassignment hemitted
                      simp [let?, resultValue?, htype,
                        hvalue, hobject, hrender]
      | uproj index fvarId =>
          cases hobject : context.local fvarId with
          | error error =>
              simp only [Direct.emitLet, htype, hvalue, hobject,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok object =>
              cases hindex :
                  Direct.natLiteral context index with
              | error error =>
                  simp only [Direct.emitLet, htype, hvalue, hobject,
                    hindex, Bind.bind, Except.bind] at hemitted
                  cases hemitted
              | ok indexExpression =>
                  cases hassignment :
                      Direct.assignment declaration
                        (Direct.runtimeCallWithPrototype
                          "lean_ctor_get_usize" .size
                          Direct.objectIndexParameterTypes
                          [object, indexExpression]) with
                  | error error =>
                      simp only [Direct.emitLet, htype, hvalue,
                        hobject, hindex, hassignment, Bind.bind,
                        Except.bind] at hemitted
                      cases hemitted
                  | ok statement =>
                      have hrender :=
                        emitLet_uproj_render hvalue htype hobject
                          hindex hassignment hemitted
                      simp [let?, resultValue?, htype,
                        hvalue, hobject, hrender]
      | sproj wordIndex offset fvarId =>
          cases hobject : context.local fvarId with
          | error error =>
              simp only [Direct.emitLet, htype, hvalue, hobject,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok object =>
              cases hoperation :
                  Direct.scalarProjectionName? declaration.type with
              | none =>
                  simp only [Direct.emitLet, htype, hvalue, hobject,
                    hoperation, Bind.bind, Except.bind] at hemitted
                  cases hemitted
              | some operation =>
                  cases hoffset :
                      Direct.offsetExpression context wordIndex
                        offset with
                  | error error =>
                      simp only [Direct.emitLet, htype, hvalue,
                        hobject, hoperation, hoffset, Bind.bind,
                        Except.bind] at hemitted
                      cases hemitted
                  | ok offsetExpression =>
                      cases hassignment :
                          Direct.assignment declaration
                            (Direct.runtimeCallWithPrototype operation
                              targetType Direct.objectIndexParameterTypes
                              [object, offsetExpression]) with
                      | error error =>
                          simp only [Direct.emitLet, htype, hvalue,
                            hobject, hoperation, hoffset, hassignment,
                            Bind.bind, Except.bind]
                            at hemitted
                          cases hemitted
                      | ok statement =>
                          have hrender :=
                            emitLet_sproj_render hvalue htype hobject
                              hoperation hoffset hassignment hemitted
                          simp [let?, resultValue?, htype,
                            hvalue, hobject, hoperation, hrender]
      | fap functionName arguments =>
          cases happlication :
              Direct.emitFullApplication
                context declaration functionName arguments with
          | error error =>
              simp only [Direct.emitLet, htype, hvalue, happlication,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok applicationStatements =>
              have houter :=
                emitLet_fullApplication_render hvalue htype
                  happlication hemitted
              have hproduction :=
                emitFullApplication_text happlication
              simpa [let?, resultValue?, htype, hvalue,
                houter] using hproduction
      | pap functionName arguments =>
          cases happlication :
              Direct.emitPartialApplication
                context declaration functionName arguments with
          | error error =>
              simp only [Direct.emitLet, htype, hvalue, happlication,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok applicationStatements =>
              have houter :=
                emitLet_partialApplication_render hvalue htype
                  happlication hemitted
              have hproduction :=
                emitPartialApplication_text happlication
              simpa [let?, resultValue?, htype, hvalue,
                houter] using hproduction
      | reset objectFields fvarId =>
          cases hobject : context.local fvarId with
          | error error =>
              simp only [Direct.emitLet, htype, hvalue, hobject,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok object =>
              cases hreleases :
                  (List.range objectFields).mapM
                    (emitResetRelease context object) with
              | error error =>
                  simp only [Direct.emitLet, htype, hvalue, hobject]
                    at hemitted
                  change
                    (do
                      let releases ←
                        (List.range objectFields).mapM
                          (emitResetRelease context object)
                      let exclusive :=
                        Surface.Statement.block
                          (releases ++
                            [← Direct.assignment declaration object])
                      let shared :=
                        Surface.Statement.block
                          [.expression
                              (Direct.runtimeCallWithPrototype
                                "lean_dec_ref" .void
                                Direct.objectParameterTypes
                                [object]),
                            ← Direct.assignment declaration
                              (← Direct.zeroObject context)]
                      return [Surface.Statement.ifThenElse .compact
                        (Direct.runtimeCallWithPrototype
                          "lean_is_exclusive" .bool
                          Direct.objectParameterTypes [object])
                        exclusive shared]) =
                      .ok statements
                    at hemitted
                  simp only [hreleases, Bind.bind, Except.bind]
                    at hemitted
                  cases hemitted
              | ok releases =>
                  change
                    (List.range objectFields).mapM
                        (fun index => do
                          return Surface.Statement.expression
                            (Direct.runtimeCallWithPrototype
                              "lean_ctor_release" .void
                              Direct.ctorReleaseParameterTypes
                              [object,
                                ← Direct.natLiteral context index])) =
                      .ok releases
                    at hreleases
                  simp only [Bind.bind, Pure.pure, Except.bind,
                    Except.pure] at hreleases
                  cases hexclusiveAssignment :
                      Direct.assignment declaration object with
                  | error error =>
                      simp only [Direct.emitLet, htype, hvalue,
                        hobject, Bind.bind, Except.bind] at hemitted
                      erw [hreleases] at hemitted
                      simp only at hemitted
                      rw [hexclusiveAssignment] at hemitted
                      simp only at hemitted
                      cases hemitted
                  | ok exclusiveAssignment =>
                      cases hzero : Direct.zeroObject context with
                      | error error =>
                          simp only [Direct.emitLet, htype, hvalue,
                            hobject, Bind.bind, Except.bind] at hemitted
                          erw [hreleases] at hemitted
                          simp only
                            at hemitted
                          rw [hexclusiveAssignment] at hemitted
                          simp only
                            at hemitted
                          rw [hzero] at hemitted
                          simp only at hemitted
                          cases hemitted
                      | ok zero =>
                          cases hsharedAssignment :
                              Direct.assignment declaration zero with
                          | error error =>
                              simp only [Direct.emitLet, htype,
                                hvalue, hobject, Bind.bind,
                                Except.bind] at hemitted
                              erw [hreleases] at hemitted
                              simp only
                                at hemitted
                              rw [hexclusiveAssignment] at hemitted
                              simp only
                                at hemitted
                              rw [hzero] at hemitted
                              simp only
                                at hemitted
                              rw [hsharedAssignment] at hemitted
                              simp only at hemitted
                              cases hemitted
                          | ok sharedAssignment =>
                              have hrender :=
                                emitLet_reset_render hvalue htype
                                  hobject hreleases
                                  hexclusiveAssignment hzero
                                  hsharedAssignment hemitted
                              simp [let?, resultValue?,
                                htype, hvalue, hobject, hrender]
      | reuse fvarId info updateHeader arguments =>
          cases hobject : context.local fvarId with
          | error error =>
              simp only [Direct.emitLet, htype, hvalue, hobject,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok object =>
              cases harguments :
                  Direct.emitArgs context arguments with
              | error error =>
                  simp only [Direct.emitLet, htype, hvalue, hobject,
                    harguments, Bind.bind, Except.bind] at hemitted
                  cases hemitted
              | ok surfaceArguments =>
                  cases hallocation :
                      Direct.ctorAllocation context info with
                  | error error =>
                      simp only [Direct.emitLet, htype, hvalue,
                        hobject, harguments, hallocation, Bind.bind,
                        Except.bind] at hemitted
                      cases hemitted
                  | ok allocation =>
                      cases hfreshAssignment :
                          Direct.assignment declaration allocation with
                      | error error =>
                          simp only [Direct.emitLet, htype, hvalue,
                            hobject, harguments, hallocation,
                            hfreshAssignment, Bind.bind, Except.bind]
                            at hemitted
                          cases hemitted
                      | ok freshAssignment =>
                          cases hupdate : updateHeader with
                          | false =>
                              cases hreusedAssignment :
                                  Direct.assignment declaration
                                    object with
                              | error error =>
                                  simp only [Direct.emitLet, htype,
                                    hvalue, hobject, harguments,
                                    hallocation, hfreshAssignment,
                                    hupdate, Bool.false_eq_true,
                                    ite_false, hreusedAssignment,
                                    Bind.bind, Except.bind]
                                    at hemitted
                                  cases hemitted
                              | ok reusedAssignment =>
                                  cases hsetters :
                                      Direct.ctorSetStatements context
                                        (.local
                                          (Direct.binderName
                                            declaration.binderName)
                                          targetType)
                                        surfaceArguments with
                                  | error error =>
                                      simp only [Direct.emitLet, htype,
                                        hvalue, hobject, harguments,
                                        hallocation, hfreshAssignment,
                                        hupdate, Bool.false_eq_true,
                                        ite_false, hreusedAssignment,
                                        hsetters, Bind.bind, Pure.pure,
                                        Except.bind, Except.pure]
                                        at hemitted
                                      cases hemitted
                                  | ok setters =>
                                      have hrender :=
                                        emitLet_reuse_render
                                          hvalue htype hobject
                                          harguments hallocation
                                          hfreshAssignment
                                          (by simp [hupdate])
                                          hreusedAssignment hsetters
                                          hemitted
                                      simp [let?,
                                        resultValue?, htype, hvalue,
                                        hobject, harguments, hupdate,
                                        hrender]
                          | true =>
                              cases htag :
                                  Direct.natLiteral context
                                    info.cidx with
                              | error error =>
                                  simp only [Direct.emitLet, htype,
                                    hvalue, hobject, harguments,
                                    hallocation, hfreshAssignment,
                                    hupdate, ite_true, htag, Bind.bind,
                                    Except.bind] at hemitted
                                  cases hemitted
                              | ok tag =>
                                  cases hreusedAssignment :
                                      Direct.assignment declaration
                                        object with
                                  | error error =>
                                      simp only [Direct.emitLet, htype,
                                        hvalue, hobject, harguments,
                                        hallocation, hfreshAssignment,
                                        hupdate, ite_true, htag,
                                        hreusedAssignment, Bind.bind,
                                        Except.bind] at hemitted
                                      cases hemitted
                                  | ok reusedAssignment =>
                                      cases hsetters :
                                          Direct.ctorSetStatements
                                            context
                                            (.local
                                              (Direct.binderName
                                                declaration.binderName)
                                              targetType)
                                            surfaceArguments with
                                      | error error =>
                                          simp only [Direct.emitLet,
                                            htype, hvalue, hobject,
                                            harguments, hallocation,
                                            hfreshAssignment, hupdate,
                                            ite_true, htag,
                                            hreusedAssignment,
                                            hsetters, Bind.bind,
                                            Pure.pure, Except.bind,
                                            Except.pure] at hemitted
                                          cases hemitted
                                      | ok setters =>
                                          have hrender :=
                                            emitLet_reuse_render
                                              hvalue htype hobject
                                              harguments hallocation
                                              hfreshAssignment
                                              (fun _ => ⟨tag, htag⟩)
                                              hreusedAssignment
                                              hsetters hemitted
                                          simp [let?,
                                            resultValue?, htype,
                                            hvalue, hobject,
                                            harguments, hupdate,
                                            hrender]
      | box type fvarId =>
          cases hlocal : context.local fvarId with
          | error error =>
              simp only [Direct.emitLet, htype, hvalue, hlocal,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok value =>
              cases hassignment :
                  Direct.assignment declaration
                    (Direct.runtimeCallWithPrototype
                      (Direct.boxOperationName type)
                      .leanObjectPointer
                      (Direct.boxOperationParameterTypes type)
                      [value]) with
              | error error =>
                  simp only [Direct.emitLet, htype, hvalue, hlocal,
                    hassignment, Bind.bind, Except.bind] at hemitted
                  cases hemitted
              | ok statement =>
                  have hrender :=
                    emitLet_box_render hvalue htype hlocal
                      hassignment hemitted
                  simp [let?, resultValue?, htype, hvalue,
                    hlocal, hrender]
      | unbox fvarId =>
          cases hlocal : context.local fvarId with
          | error error =>
              simp only [Direct.emitLet, htype, hvalue, hlocal,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok value =>
              cases hassignment :
                  Direct.assignment declaration
                    (Direct.runtimeCallWithPrototype
                      (Direct.unboxOperationName declaration.type)
                      (Direct.unboxOperationResultType declaration.type)
                      Direct.objectParameterTypes
                      [value]) with
              | error error =>
                  simp only [Direct.emitLet, htype, hvalue, hlocal,
                    hassignment, Bind.bind, Except.bind] at hemitted
                  cases hemitted
              | ok statement =>
                  have hrender :=
                    emitLet_unbox_render hvalue htype hlocal
                      hassignment hemitted
                  simp [let?, resultValue?, htype, hvalue,
                    hlocal, hrender]
      | isShared fvarId =>
          cases hlocal : context.local fvarId with
          | error error =>
              simp only [Direct.emitLet, htype, hvalue, hlocal,
                Bind.bind, Except.bind] at hemitted
              cases hemitted
          | ok value =>
              cases hassignment :
                  Direct.assignment declaration
                    (.unary .logicalNot
                      (Direct.runtimeCallWithPrototype
                        "lean_is_exclusive" .bool
                        Direct.objectParameterTypes [value])
                      (.int .signed)) with
              | error error =>
                  simp only [Direct.emitLet, htype, hvalue, hlocal,
                    hassignment, Bind.bind, Except.bind] at hemitted
                  cases hemitted
              | ok statement =>
                  have hrender :=
                    emitLet_isShared_render hvalue htype hlocal
                      hassignment hemitted
                  simp [let?, resultValue?, htype, hvalue,
                    hlocal, hrender]

end LeanCodegen.EmitC.ConstructorCorrespondence
