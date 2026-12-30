/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Claim
public import CertiLean.Contract.Rows.Inline.Row
public import CertiLean.Tactic.Certify.Built.Inline
public import CertiLean.Tactic.Certify.Counted.InitialClaim
public import CertiLean.Tactic.Certify.Decision
public import CertiLean.Tactic.Certify.HeaderNumbers

/-!
# Header rows for transcribed bodies of runtime functions

An `@[extern]` function `f` has no C body of its own: the C code of its callers calls its C
function `symbol`, and when `symbol` is a `static inline` function of `lean.h` each compiled caller
links that body. `headerRoute? f` certifies `f` with total correctness from the header row of `f` and
`symbol` (`Header.headerTheorem?`, the rows registered by `@[header_row]` in the modules
recognized by `isHeaderRow`), one lookup over the whole table, the same for every row:

* `f.certified.computes`: the statement of the row's theorem, proved by it: for every program,
  runtime interface and distinct parameter identifiers, the call of the Clight body of `symbol` on
  the Clight values of the arguments returns the Clight value of `f` applied to them, from every
  memory, to every continuation (`Runtime.Header.Inline.Computes`);
* `f.certified.total`: `Source.Claim.TotalCorrect` of that body at Clight, from
  `f.certified.computes` by `Tactic.Header.totalCorrect_of_computes` (`Header.Row.totalCorrect`):
  every execution from a call on the arguments ends, and ends with the Clight value of `f` applied
  to them.

Both quantify over every program and runtime interface; a row under the premise
`System.Platform.numBits = 64` (`Header.isPlatformPremise`) gives theorems under it, for 64-bit
targets only. The certificate kind is `computes` and the fragment `header`. What is trusted beyond
the kernel and the three standard axioms is that the Clight body of the row is the `lean.h` text of
`symbol` (`headerTrusted`). A function whose symbol has no row is rejected in R with the reason
naming the missing row (`noRowReason`); a function with `@[implemented_by]` beside `@[extern]` is
left to the other phases. The route covers every row of the table, not one function.

A function with no `@[header_row]` row but a total correctness row (`@[header_total]`,
`Contract.Rows.Claim`, `totalRowOf?`), whose arguments and result relations represent (the
`double`s of `lean_float_add`, `Tactic.Header.LeanFloat`), gets `f.certified.total` alone, the row's
statement at `f` (`totalRowRoute`), with the same fragment and trusted transcription and the
certificate kind `total`: there is no `f.certified.computes`.

A function with neither row and a row of `Tactic.Header.Inline` (`inlineClaim?`) gets
`f.certified.refines` (`inlineRoute`), compiler IR → C refinement: the call of the body on values that represent the
arguments of a source step of `f` returns a value that represents its result. Such a row serves a
body that calls functions of the runtime, including the natural and signed trailing-zero
counters from runtime/object.cpp, and a function that Lean defines as `opaque`. The
theorem has the contracts of the functions that the body calls as premises, those of the data layers
(`lean_inc`, `lean_is_scalar`) included, and the report names them (`HeaderRow.contracts`), as it
names the other functions that the body calls, which no covered call reaches
(`HeaderRow.unreached`), and the conditions of the claim on the memory of the caller
(`Header.Inline.tieText?`). With `certified.callerHeaps` a row with such conditions also gets
`f.certified.refines_graph` (`graphProof?`), the claim on every caller graph of objects, whose
memory the construction supplies. Arithmetic and conversions with a proof on the full
input domain also gets `f.certified.total`, including calls on big integers.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab

/-- The fragment of the header route in the reports. -/
def headerFragment : String := "header"

/-- The reason for an `@[extern]` function `f` with the C function `symbol` and no header row. -/
def noRowReason (f : Name) (symbol : String) : String :=
  s!"extern: implemented by the C function {symbol}; no header row of {f} and {symbol} \
    (`@[header_row {f} \"{symbol}\"]`, `Tactic.Header.headerTheorem?`)"

/-- The classification builtins are lowered to IEEE field tests. Each
bit cast is a load of the same bytes in the other representation.
The extrema use the portable branches when the compiler lacks the
elementwise builtins. The builtins themselves are outside the claim. -/
private def floatSource? (symbol : String) : Option String :=
  match symbol with
  | "lean_float_isnan" => some "runtime/object.cpp:2007 (IEEE masks)"
  | "lean_float_isfinite" => some "runtime/object.cpp:2008 (IEEE masks)"
  | "lean_float_isinf" => some "runtime/object.cpp:2009 (IEEE masks)"
  | "lean_float_of_bits" => some "runtime/object.cpp:2018–2024 (IEEE masks, byte copy, x86 NaN)"
  | "lean_float_to_bits" => some "runtime/object.cpp:2026–2035 (IEEE masks and byte copy)"
  | "lean_float32_isnan" => some "runtime/object.cpp:2059 (IEEE masks)"
  | "lean_float32_isfinite" => some "runtime/object.cpp:2060 (IEEE masks)"
  | "lean_float32_isinf" => some "runtime/object.cpp:2061 (IEEE masks)"
  | "lean_float32_of_bits" => some "runtime/object.cpp:2070–2076 (IEEE masks, byte copy, x86 NaN)"
  | "lean_float32_to_bits" => some "runtime/object.cpp:2078–2087 (IEEE masks and byte copy)"
  | "lean_float_minimum" => some "lean.h:3467–3484 (portable fallback, IEEE masks)"
  | "lean_float_minimum_number" => some "lean.h:3486–3507 (portable fallback, IEEE masks)"
  | "lean_float_maximum" => some "lean.h:3509–3526 (portable fallback, IEEE masks)"
  | "lean_float_maximum_number" => some "lean.h:3528–3549 (portable fallback, IEEE masks)"
  | "lean_float32_minimum" => some "lean.h:3631–3648 (portable fallback, IEEE masks)"
  | "lean_float32_minimum_number" => some "lean.h:3650–3671 (portable fallback, IEEE masks)"
  | "lean_float32_maximum" => some "lean.h:3673–3690 (portable fallback, IEEE masks)"
  | "lean_float32_maximum_number" => some "lean.h:3692–3713 (portable fallback, IEEE masks)"
  | _ => none

/-- Runtime bodies outside lean.h and specific branches within it. This is
report metadata. The checked row determines the claim and its callees. -/
def runtimeSource? (symbol : String) : Option String :=
  if let some source := floatSource? symbol then some source
  else if symbol == Source.Model.NumberOp.natTrailingZeros.symbol then
    some "runtime/object.cpp:1732–1739 and lean.h:366–368,1708–1713"
  else if symbol == Source.Model.NumberOp.trailingZeros.symbol then
    some "runtime/object.cpp:1732–1734,1741–1745 and lean.h:366–368,1708–1713,1969–1975"
  else match symbol with
    | "lean_uint64_mul_mod" => some "lean.h:2371–2394 (portable fallback without __uint128_t)"
    | "lean_system_platform_windows" => some "runtime/platform.cpp:20–26 (Linux release)"
    | "lean_system_platform_osx" => some "runtime/platform.cpp:28–34 (Linux release)"
    | "lean_system_platform_linux" => some "runtime/platform.cpp:36–42 (Linux release)"
    | "lean_system_platform_emscripten" => some "runtime/platform.cpp:44–50 (Linux release)"
    | "lean_system_platform_nbits" => some "runtime/platform.cpp:12–18 on LP64"
    | "lean_expr_mk_data" => some "kernel/expr.cpp:96–105 (tagged range below 2^20)"
    | "lean_expr_mk_app_data" => some "kernel/expr.cpp:107–116 and lean.h:2425–2432"
    | "lean_expr_data" =>
      some "lean.h:621–623,772,849–857,929–932,3724–3726 (stored cache of represented expressions)"
    | "lean_level_mk_data" => some "kernel/level.cpp:42–50 (tagged depth below 2^24)"
    | "lean_nat_hash" => some "lean.h:1889 (tagged inputs below 2^63 only)"
    | "lean_nat_log2" => some "runtime/object.cpp:1708–1721 (tagged inputs below 2^63 only)"
    | "lean_nat_shiftl" => some "lean.h:1891–1908 (results below 2^63 only, any count at zero)"
    | "lean_string_validate_utf8" =>
      some "runtime/object.cpp:2170–2173, runtime/utf8.cpp:132–185 and lean.h:775,1258,1267"
    | "lean_string_utf8_get" =>
      some "runtime/object.cpp:2314–2382 and lean.h:1444 (all tagged raw indices)"
    | "lean_string_utf8_get_opt" =>
      some ("runtime/object.cpp:2314–2354,2418–2435 and lean.h:3225–3236 " ++
        "(all tagged indices and MPZ indices at or beyond the end, fresh constructor on success)")
    | "lean_string_utf8_get_bang" =>
      some "runtime/object.cpp:2314–2354,2442–2456 (tagged character starts before the end)"
    | "lean_string_is_valid_pos" =>
      some "runtime/object.cpp:2493–2508 (all tagged raw indices)"
    | "lean_string_utf8_next" =>
      some "runtime/object.cpp:2466–2483 and lean.h:1708–1713 (tagged next index)"
    | "lean_string_utf8_prev" =>
      some "runtime/object.cpp:2493–2495,2543–2559 (all tagged raw indices)"
    | "lean_byte_array_compare" =>
      some "runtime/object.cpp:2290–2299 and lean.h:1258,1267,1365 (portable memcmp lowering)"
    | "lean_byte_array_dec_lt" =>
      some "runtime/object.cpp:2271–2276 and lean.h:1258,1267,1366 (portable memcmp lowering)"
    | "lean_string_compare" =>
      some "runtime/object.cpp:2279–2288 and lean.h:1450–1454,1566 (portable memcmp lowering)"
    | "lean_string_memcmp" | "lean_string_memcmp_lt" | "lean_string_memcmp_compare" =>
      some ("runtime/object.cpp:2609–2634 and lean.h:1571–1573 " ++
        "(portable memcmp lowering, tagged offsets and count, slices in bounds)")
    | "lean_string_hash" =>
      some ("runtime/object.cpp:2599–2603, lean.h:776,1450–1454 and runtime/hash.cpp:15–59 " ++
        "(aligned UTF-8 excluding terminal NUL)")
    | "lean_byte_array_hash" =>
      some ("runtime/object.cpp:2762–2764, lean.h:775,1258,1267 and runtime/hash.cpp:15–59 " ++
        "(aligned bytes, empty data pointer valid or one past)")
    | "lean_get_githash" => some "runtime/platform.cpp:52 (build revision literal)"
    | "lean_internal_has_llvm_backend" => some "runtime/platform.cpp:54–60 (release build)"
    | "lean_internal_has_address_sanitizer" => some "runtime/platform.cpp:62–72 (release build)"
    | "lean_internal_is_multi_thread" => some "runtime/platform.cpp:74–80 (release build)"
    | "lean_internal_is_debug" => some "runtime/platform.cpp:82–88 (release build)"
    | "lean_internal_get_default_verbose" => some "util/options.cpp:15–17,26–28"
    | "lean_internal_get_believer_trust_level" => some "library/elab_environment.cpp:69–72"
    | "lean_internal_get_default_max_heartbeat" => some "runtime/interrupt.cpp:20–26 (release build)"
    | "lean_internal_get_default_max_memory" => some "runtime/memory.cpp:117–123 (release build)"
    | "lean_closure_max_args" => some "runtime/object.cpp:2918–2920 and lean.h:48,366,1708–1716"
    | "lean_max_small_nat" => some "runtime/object.cpp:2922–2924 and lean.h:366,1688,1708–1713"
    | _ => none

/-- The source of the Clight transcription for this runtime function. -/
def headerTrusted (symbol : String) : String :=
  match runtimeSource? symbol with
  | some source => s!"the Clight row transcribes {symbol} from {source} (docs/TRUST.md)"
  | none => s!"the Clight body of the row is the transcription of the lean.h text of {symbol} \
      (docs/TRUST.md)"

/-- The row of the `@[extern]` function `f` that `lookup f symbol` finds for its C function
`symbol`, when a header table module declares its theorem: the C function and the theorem,
`none` when `f` has no C function or no such row. -/
def rowOf? (lookup : Name → String → CoreM (Option Name)) (f : Name) :
    CoreM (Option (String × Name)) := do
  let env ← getEnv
  let some symbol := getExternNameFor env `c f | return none
  let some row ← lookup f symbol | return none
  return if isHeaderRow env row then some (symbol, row) else none

/-- The header row of the `@[extern]` function `f` that a header table module registers
(`@[header_row]`): its C function and theorem, `none` when `f` has no C function or no such row. -/
def headerRowOf? (f : Name) : CoreM (Option (String × Name)) :=
  rowOf? Header.headerTheorem? f

/-- The total correctness header row of the `@[extern]` function `f` that a header table module
registers (`@[header_total]`, `Contract.Rows.Claim`): its C function and theorem, `none` when `f`
has no C function or no such row. -/
def totalRowOf? (f : Name) : CoreM (Option (String × Name)) :=
  rowOf? Header.headerTotalTheorem? f

/-- Whether the statement `type` of a row has the premise `System.Platform.numBits = 64`. -/
def hasPlatformPremise (type : Expr) : MetaM Bool :=
  forallTelescope type fun xs _ => xs.anyM fun x => return Header.isPlatformPremise (← inferType x)

/-- The scope of the total correctness theorem of the row `computes`: every runtime interface, a scalar per
argument value (the explicit binders that are not proofs and do not occur in the program, the
runtime interface and the function of the `Computes` conclusion, as in `Header.Row.totalCorrect`)
and a scalar result. -/
def headerScope (computes : Name) : MetaM TotalScope := do
  forallTelescope (← getConstInfo computes).type fun xs body => do
    let fixed := body.getAppArgs.toList.take 3
    let values ← xs.filterM fun x => do
      let decl ← x.fvarId!.getDecl
      return decl.binderInfo.isExplicit && !(← isProp decl.type) &&
        !fixed.any (·.containsFVar x.fvarId!)
    return { runtime := .every, inputs := values.toList.map fun _ => .scalar, output := .scalar }

/-- The representation of a value of `type` in a total correctness header row: a `Float` by the bits of a
`double` (the relations of `Tactic.Header.LeanFloat`) and a `Float32` by the bits of a `float`
(those of `Tactic.Header.LeanFloat32`). The binder index is an enum byte, widened to UInt64. -/
def totalRowRepresentation (type : Expr) : MetaM TotalRepresentation := do
  let type ← whnfR type
  if type.isConstOf ``Float then return .float
  if type.isConstOf ``Float32 then return .float32
  if type.isConstOf ``BinderInfo || type.isConstOf ``UInt64 then return .scalar
  throwError "no level-(3) header row represents a value of {type}"

/-- The scope of the total correctness theorem of a row of `f`: every runtime interface, and the
representation (`totalRowRepresentation`) of each explicit argument of `f` and of its result. -/
def totalRowScope (f : Name) : MetaM TotalScope := do
  forallTelescopeReducing (← getConstInfo f).type fun xs result => do
    let explicit ← xs.filterM fun x => return (← x.fvarId!.getBinderInfo).isExplicit
    return { runtime := .every,
             inputs := ← explicit.toList.mapM fun x => do totalRowRepresentation (← inferType x),
             output := ← totalRowRepresentation result }

/-- H for a total correctness header row `row` of `f` and `symbol` (`totalRowOf?`): the certificate
`f.certified.total`, the statement of `row` with its function written as `f`
(`Header.totalRowStatement`), proved by `row`, after the audit of its axioms. It is the principal
certificate as well (kind `total`): there is no `Computes` statement of one value. -/
def totalRowRoute (f : Name) (symbol : String) (row : Name) : DecisionM (Option Certified) := do
  let total := f ++ `certified ++ `total
  if (← getEnv).contains total then
    reject "R (record)" s!"{total} exists already; certilean adds it"
  let mark ← Mark.now
  let info ← getConstInfo row
  let type ← inPhase "K (kernel)" (Header.totalRowStatement f row info.type)
  let scope ← inPhase "K (kernel)" (totalRowScope f)
  let platform := if (← inPhase "K (kernel)" (hasPlatformPremise info.type)) then
      " Under `System.Platform.numBits = 64`: for 64-bit targets only." else ""
  let kernel ← inPhase "K (kernel)" do
    addTheorem total type (mkConst row (info.levelParams.map mkLevelParam))
      s!"**Lean source → C correctness** (`Source.Claim.TotalCorrect` over `Source.Claim.clightSystem`) of \
        the Clight body of `{symbol}`, the C function of `{f}`, for arguments and results that \
        the relations of the Lean source → C header row `{row}` represent: every execution from a call \
        on Clight values that represent the arguments, from every memory, ends, and ends with a \
        Clight value that represents `{f}` applied to them.{platform} \
        Trusted: {headerTrusted symbol}."
  let cost ← StepCost.since mark "total" [total] kernel
  let axioms ← auditedAxioms [total]
  return some {
    fragment := headerFragment, refines := total, kind := .total, returns? := none,
    total? := some total, totalScope? := some scope, axioms,
    kernelHeartbeats := #[("total", kernel.heartbeats)], costs := #[cost] }

/-- The theorem about the C function of an `@[extern]` function that the header route certifies the
function by. -/
structure HeaderRow where
  /-- The C function. -/
  symbol : String
  /-- The theorem. -/
  row : Name
  /-- The certificate that it gives: `computes` for a `@[header_row]`, `total` for a
  `@[header_total]` and `refines` for a row of `Tactic.Header.Inline`. -/
  kind : CertificateKind
  /-- Whether the theorem has the premise `System.Platform.numBits = 64` (`hasPlatformPremise`). In
  the report also whether any listed claim of the function has it (`HeaderRow.ofClaims`). -/
  platform : Bool := false
  /-- The external functions that the body reaches, whose contracts the theorem has as premises. -/
  contracts : List String := []
  /-- The other functions that the body calls. The theorem has no premise about them, and no call that
  it covers reaches them. -/
  unreached : List String := []
  /-- Whether the function is opaque in Lean, so that the claim gives its source step
  (`Header.Inline.Step.given`). -/
  given : Bool := false

/-- What the certificate of a row trusts beyond the kernel: the transcription of the body, the
contracts of the functions that it calls, and for an opaque function the source step. The functions
that no covered call reaches follow, as the claim says nothing about a call that reaches one. -/
def HeaderRow.trusted (row : HeaderRow) : String :=
  headerTrusted row.symbol ++ (if row.contracts.isEmpty then "" else
    s!", and the contracts of {", ".intercalate row.contracts}, which the body calls") ++
  (if row.given then ", and the source step of the claim, since the function is opaque in Lean"
    else "") ++
  if row.unreached.isEmpty then "" else
    s!"; the claim covers no call that reaches {", ".intercalate row.unreached}"

/-- The row that the header route certifies `f` by, `none` when `f` has none. -/
def headerRow? (f : Name) : MetaM (Option HeaderRow) := do
  let platform (row : Name) : MetaM Bool := do hasPlatformPremise (← getConstInfo row).type
  if let some (symbol, row) ← headerRowOf? f then
    return some { symbol, row, kind := .computes, platform := ← platform row }
  if let some (symbol, row) ← totalRowOf? f then
    return some { symbol, row, kind := .total, platform := ← platform row }
  let some found ← Header.Inline.inlineClaim? f | return none
  let row := found.row
  return some {
    symbol := row.symbol, row := row.claim, kind := .refines, contracts := row.externals
    unreached := row.unreached
    given := found.statement.getForallBody.getAppArgs[0]?.any
      (·.isAppOfArity ``Header.Inline.Step.given 2)
    platform := ← hasPlatformPremise found.statement }

/-- What the claim `statement` of a row of `Tactic.Header.Inline` asks of the memory of the caller,
as a sentence: the conditions of its tie (`Header.Inline.tieText?`). -/
def tieSentence (env : Environment) (statement : Expr) : String :=
  if statement.getForallBody.isAppOfArity ``Header.Inline.RefinesLiteral 3 then
    " The call reads the C string literal installed by global initialization."
  else match statement.getForallBody.getAppArgs[1]?.bind (Header.Inline.tieText? env) with
  | some (premises, ties) => if (premises ++ ties).isEmpty then "" else
      s!" The call starts in a memory with {", ".intercalate (premises ++ ties).toList}."
  | none => " The conditions on the memory of the caller are those of the statement."

/-- The claim `refines`, whose statement is `statement`, on every caller graph of objects
(`Header.Inline.Refines.graph`), under the platform premise of the statement if it has one: `none`
when no instance of `Header.Inline.OnGraphs` says that the construction of a graph proves the
tie, and for a statement of another form, which is recorded (`noteOtherForm`). -/
def graphProof? (refines : Name) (statement : Expr) : MetaM (Option Expr) :=
  forallTelescope statement fun premises claim => do
    -- An object graph does not initialize program globals.
    if claim.isAppOfArity ``Header.Inline.RefinesLiteral 3 then return none
    let (``Header.Inline.Refines, #[step, tie, code]) := claim.getAppFnArgs
      | noteOtherForm (refines.appendAfter "_graph") (toString refines) claim
        return none
    let rest ← mkFreshExprMVar (mkConst ``Header.Inline.Tie)
    let some built ← synthInstance? (mkApp2 (mkConst ``Header.Inline.OnGraphs) tie rest)
      | return none
    mkLambdaFVars premises <| ← instantiateMVars <| mkAppN (mkConst ``Header.Inline.Refines.graph)
      #[step, tie, rest, code, built, mkAppN (mkConst refines) premises]

/-- Record the inline refinement, the caller graph proof where requested,
and a Lean source theorem when the body has a total-correctness family. -/
def inlineRoute (f : Name) (found : Header.Inline.Found) : DecisionM (Option Certified) := do
  let refines := f ++ `certified ++ `refines
  if (← getEnv).contains refines then
    reject "R (record)" s!"{refines} exists already; certilean adds it"
  let mark ← Mark.now
  let some row ← inPhase "R (record)" (headerRow? f) | return none
  let kernel ← inPhase "K (kernel)" do
    addTheorem refines found.statement found.proof
      s!"**Compiler IR → C refinement** of the Clight body of \
        `{row.symbol}`, the C function of `{f}`: in every program that defines the body and what it \
        calls as the runtime source specifies, a call on values that represent the arguments of a source step of \
        `{f}` returns a value that represents its result.\
        {tieSentence (← getEnv) found.statement} From the row `{row.row}`. \
        Trusted: {row.trusted}."
  let cost ← StepCost.since mark "refines" [refines] kernel
  let mut names := [refines]
  let mut kernels := #[("refines", kernel.heartbeats)]
  let mut costs := #[cost]
  if certified.callerHeaps.get (← getOptions) then
    let start ← Mark.now
    if let some proof ← inPhase "K (kernel)" (graphProof? refines found.statement) then
      let graph := f ++ `certified.refines_graph
      let checked ← inPhase "K (kernel)" do
        addTheorem graph (← inferType proof) proof
          s!"The call of `{row.symbol}` on each caller graph of objects. The construction \
            supplies the memory with the headers, the contents, the counts and the write \
            permissions of the objects, none of which has the linear mark. Trusted: {row.trusted}."
      names := graph :: names
      kernels := kernels.push ("graph", checked.heartbeats)
      costs := costs.push (← StepCost.since start "graph" [graph] checked)
  let mut total? := none
  let mut totalScope? := none
  if let some (type, proof, scope) ← inPhase "K (kernel)" (inlineTotal? f found) then
    let total := f ++ `certified.total
    if (← getEnv).contains total then
      reject "R (record)" s!"{total} exists already; certilean adds it"
    let start ← Mark.now
    let checked ← inPhase "K (kernel)" do
      addTheorem total type proof
        s!"**Lean source → C correctness** of `{row.symbol}`. On every represented input, \
          the Clight body terminates and returns the value of `{f}`. {scope.text}. \
          This uses {row.trusted}."
    total? := some total
    totalScope? := some scope
    names := total :: names
    kernels := kernels.push ("total", checked.heartbeats)
    costs := costs.push (← StepCost.since start "total" [total] checked)
  return some {
    fragment := headerFragment, refines, kind := .refines, returns? := none, total?, totalScope?,
    totalReason? := if total?.isSome then none else
      some s!"the claim relates the C function to the source step of {f}, not to a Lean definition"
    axioms := ← auditedAxioms names
    kernelHeartbeats := kernels, costs }

/-- H: the header route for `f` (module docstring): `none` when `f` has no C function or also has
`@[implemented_by]`; a rejection in R naming the missing row when `f` has no row; at a header row
(`headerRowOf?`) the certificate `f.certified.computes` (kind `computes`) with
`f.certified.total`, after the audit of their axioms; otherwise, at a total correctness row
(`totalRowOf?`), the certificate `f.certified.total` alone (kind `total`, `totalRowRoute`), and at a
row of `Tactic.Header.Inline` the certificate `f.certified.refines` and its source theorem
when available (`inlineRoute`). -/
def headerRoute? (f : Name) : DecisionM (Option Certified) := do
  let env ← getEnv
  let some symbol := getExternNameFor env `c f | return none
  if (Compiler.getImplementedBy? env f).isSome then return none
  let some (_, row) ← inPhase "R (record)" (headerRowOf? f)
    | match ← inPhase "R (record)" (totalRowOf? f) with
      | some (_, row) => totalRowRoute f symbol row
      | none => match ← inPhase "R (record)" (Header.Inline.inlineClaim? f) with
        | some found => inlineRoute f found
        | none => reject "R (record)" (noRowReason f symbol)
  let ns := f ++ `certified
  for suffix in [`computes, `total] do
    if env.contains (ns ++ suffix) then
      reject "R (record)" s!"{ns ++ suffix} exists already; certilean adds it"
  let mark ← Mark.now
  let info ← getConstInfo row
  let computes := ns ++ `computes
  let platform := if (← inPhase "K (kernel)" (hasPlatformPremise info.type)) then
      " Under `System.Platform.numBits = 64`: for 64-bit targets only." else ""
  let trusted := s!" Trusted: {headerTrusted symbol}."
  let kernel ← inPhase "K (kernel)" do
    addTheorem computes info.type (mkConst row (info.levelParams.map mkLevelParam))
      s!"The Clight body of the lean.h function `{symbol}`, the C function of `{f}`, computes \
        `{f}`: the statement of its header row `{row}` (`Runtime.Header.Inline.Computes`).\
        {platform}{trusted}"
  let computesCost ← StepCost.since mark "computes" [computes] kernel
  let mark ← Mark.now
  let total := ns ++ `total
  let (type, value) ← inPhase "K (kernel)" (Header.Row.totalCorrect { function := f, symbol, computes })
  let totalKernel ← inPhase "K (kernel)" do
    addTheorem total type value
      s!"**Lean source → C correctness** (`Source.Claim.TotalCorrect` over `Source.Claim.clightSystem`) of \
        the Clight body of `{symbol}`, the C function of `{f}`: every execution from a call on the \
        Clight values of the arguments, from every memory, ends, and ends with the Clight value of \
        `{f}` applied to them. From `{computes}` by `Tactic.Header.totalCorrect_of_computes`.\
        {platform}{trusted}"
  let totalCost ← StepCost.since mark "total" [total] totalKernel
  let axioms ← auditedAxioms [computes, total]
  return some {
    fragment := headerFragment, refines := computes, kind := .computes, returns? := none,
    total? := some total, totalScope? := some (← inPhase "K (kernel)" (headerScope row)), axioms,
    kernelHeartbeats := #[("computes", kernel.heartbeats), ("total", totalKernel.heartbeats)],
    costs := #[computesCost, totalCost] }

end CertiLean.Tactic.Certify
