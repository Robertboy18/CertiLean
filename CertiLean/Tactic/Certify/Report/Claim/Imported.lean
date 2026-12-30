/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Source.Claim.ForeignCalls
public import CertiLean.Tactic.Certify.Publication.Checked
public import CertiLean.Tactic.Certify.Publication.LocalReader
public import CertiLean.Tactic.Certify.LiveRoot.Ordered
public import CertiLean.Tactic.Certify.PersistentRef.File
public import CertiLean.Tactic.Certify.PersistentRef.Nested
public import CertiLean.Tactic.Certify.Report.Claim.Scopes
public import CertiLean.Tactic.Certify.Report.Template

/-!
# Readers of external pointer slots and directly initialized cells

Match the entire reader, including its answer relation, runtime, program,
code map and membership list. A reader checked for persistent
operations uses either the direct table or the complete counted tables
with scheduled accesses to persistent receivers.
-/

public meta section

namespace CertiLeanCertify.ImportScope

open Lean Lean.Compiler.LCNF CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify

/-- Every supplied code map is resolved at the same program as the reader. -/
def Plain (input : Closing.Input) (plan : StaticPlan) (names : List (Name × String))
    (key : Name × String) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (access : Bool)
    (program : CheckedProgram) (fn : Clight.Function) (decl : Decl .impure)
    (body : Code .impure) (asked : List Contract.Entry) (need : RouteNeeds)
    (globals : GlobalInfo) (smallTags : Bool) : Prop :=
  ∀ (gives : Source.Model.ForeignAnswers) (base : MpzGhost → Runtime.Interface),
    RouteRuntime program base (.tables gives) asked →
    ∀ other : Name → Value,
      LiveRoot.Runs (codePointerMap input.program (input.resolved.context input.runtime) other)
        input plan names key members pointers access
        (AfterCells.graphs need (codePointerMap program (input.resolved.context input.runtime) other)
          program (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
          (fun value => ((Source.Model.routePrims (.tables gives) smallTags).withWarmCells
            (Closing.tablesStored pointers [] value)).closeCallsAt globals
              (members.map Closing.Input.declaration))
          fn decl body)

/-- A closure application additionally retains the chosen callback depth,
the exact built names and all application premises of the reader proof. -/
def Nested (input : Closing.Input) (plan : StaticPlan) (names : List (Name × String))
    (key : Name × String) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (access : Bool)
    (program : CheckedProgram) (fn : Clight.Function) (decl : Decl .impure)
    (body : Code .impure) (asked : List Contract.Entry) (need : RouteNeeds)
    (globals : GlobalInfo) (smallTags : Bool) (built : List Name) : Prop :=
  ∀ (gives : Source.Model.ForeignAnswers) (base : MpzGhost → Runtime.Interface),
    RouteRuntime program base (.tables gives) asked →
    ∀ other : Name → Value,
      LiveRoot.Runs (codePointerMap input.program (input.resolved.context input.runtime) other)
        input plan names key members pointers access
        (AfterCells.closureGraphs need base program
          Program.GeneratedMainInlineHeader.identifiers.projection members pointers []
          (codePointerMap program (input.resolved.context input.runtime) other)
          globals built (members.map Closing.Input.declaration) fn decl body (.tables gives) smallTags)

/-- A callback reader after startup. Its cell names, base runtime and
code map are the ones used to execute the initializer sequence. -/
def Initialized (input : Closing.Input) (plan : StaticPlan) (names : List (Name × String))
    (key : Name × String) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (access : Bool)
    (program : CheckedProgram) (fn : Clight.Function) (decl : Decl .impure)
    (body : Code .impure) (asked : List Contract.Entry) (need : RouteNeeds)
    (globals : GlobalInfo) (smallTags : Bool) (built : List Name)
    (all : List Closing.Input) (units : List CellUnit) (order : InitializerOrder)
    (inits : List (Name × Clight.Ident)) (arities : CellUnit → GlobalInfo)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (layout : RouteNeeds)
    (externs : Source.Model.Externs) : Prop :=
  ∀ base : MpzGhost → Runtime.Interface,
    RouteRuntime program base externs asked →
    ∀ other : Name → Value,
      LiveRoot.Ordered (codePointerMap input.program (input.resolved.context input.runtime) other)
        input plan names key all units order inits arities members pointers cells
        Program.GeneratedMainInlineHeader.identifiers.projection base layout access
        (AfterCells.closureGraphs need base program
          Program.GeneratedMainInlineHeader.identifiers.projection members pointers cells
          (codePointerMap program (input.resolved.context input.runtime) other)
          globals built (members.map Closing.Input.declaration) fn decl body externs smallTags)

/-- A reader without partial applications uses the direct context and
the declaration list itself to close calls. -/
def Direct (input : Closing.Input) (plan : StaticPlan) (names : List (Name × String))
    (key : Name × String) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (access : Bool)
    (program : CheckedProgram) (fn : Clight.Function) (decl : Decl .impure)
    (body : Code .impure) (asked : List Contract.Entry) (need : RouteNeeds)
    (externs : Source.Model.Externs) (smallTags : Bool) : Prop :=
  ∀ base : MpzGhost → Runtime.Interface, RouteRuntime program base externs asked →
    ∀ other : Name → Value,
      LiveRoot.Runs (codePointerMap input.program input.directContext other)
        input plan names key members pointers access
        (AfterCells.graphs need (codePointerMap input.program input.directContext other)
          program (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
          (fun value => CertiLean.Runtime.Primitives.closeCalls
            (members.map Closing.Input.declaration)
            ((Source.Model.routePrims externs smallTags).withWarmCells
              (Closing.tablesStored pointers [] value))) fn decl body)

/-- A direct reader with ordered cells uses the entry declaration's
code context and its own warm table after the initializer calls. -/
def InitializedDirect (input : Closing.Input) (plan : StaticPlan) (names : List (Name × String))
    (key : Name × String) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (access : Bool)
    (program : CheckedProgram) (fn : Clight.Function) (decl : Decl .impure)
    (body : Code .impure) (asked : List Contract.Entry) (need : RouteNeeds)
    (reader : Source.Model.Externs) (smallTags : Bool)
    (all : List Closing.Input) (units : List CellUnit) (order : InitializerOrder)
    (inits : List (Name × Clight.Ident)) (arities : CellUnit → GlobalInfo)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (layout : RouteNeeds)
    (externs : Source.Model.Externs) : Prop :=
  ∀ base : MpzGhost → Runtime.Interface, RouteRuntime program base externs asked →
    ∀ other : Name → Value,
      LiveRoot.Ordered (codePointerMap input.program input.directContext other)
        input plan names key all units order inits arities members pointers cells
        Program.GeneratedMainInlineHeader.identifiers.projection base layout access
        (AfterCells.graphs need (codePointerMap input.program input.directContext other)
          program (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
          (fun value => CertiLean.Runtime.Primitives.closeCalls
            (members.map Closing.Input.declaration)
            ((Source.Model.routePrims reader smallTags).withWarmCells
              (Closing.tablesStored pointers cells value))) fn decl body)

/-- Match the first-order continuation. Check the selected source and
runtime pair at the same answer binder before accepting either mode. -/
def Access (input : Closing.Input) (plan : StaticPlan) (names : List (Name × String))
    (key : Name × String) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (program : CheckedProgram)
    (asked : List Contract.Entry) (file : CheckedTable.File input) (externs : Source.Model.Externs)
    (header : (MpzGhost → Runtime.Interface) → MpzGhost → Runtime.Interface)
    (source : (Name → SourceValue) → CertiLean.Runtime.Primitives) :
    Prop :=
  ∀ base : MpzGhost → Runtime.Interface, RouteRuntime program base externs asked →
    ∀ other : Name → Value,
      LiveRoot.Runs (codePointerMap input.program input.directContext other)
        input plan names key members pointers true
        (AfterCells.graphs file.need.toRouteNeeds
          (codePointerMap input.program input.directContext other)
          input.program (fun w heap => header base (MpzGhost.withMalloc w heap).headed)
          source input.function input.declaration input.code)

/-- Use the same checked file after all the ordered initializer calls
and the store of the persistent root. -/
def AccessAfter (input : Closing.Input) (plan : StaticPlan) (names : List (Name × String))
    (key : Name × String) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (program : CheckedProgram)
    (asked : List Contract.Entry) (file : CheckedTable.File input) (externs : Source.Model.Externs)
    (header : (MpzGhost → Runtime.Interface) → MpzGhost → Runtime.Interface)
    (source : (Name → SourceValue) → CertiLean.Runtime.Primitives)
    (all : List Closing.Input) (units : List CellUnit) (order : InitializerOrder)
    (inits : List (Name × Clight.Ident)) (arities : CellUnit → GlobalInfo)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (layout : RouteNeeds) : Prop :=
  ∀ base : MpzGhost → Runtime.Interface, RouteRuntime program base externs asked →
    ∀ other : Name → Value,
      LiveRoot.Ordered (codePointerMap input.program input.directContext other)
        input plan names key all units order inits arities members pointers cells
        Program.GeneratedMainInlineHeader.identifiers.projection base layout true
        (AfterCells.graphs file.need.toRouteNeeds
          (codePointerMap input.program input.directContext other)
          input.program (fun w heap => header base (MpzGhost.withMalloc w heap).headed)
          source input.function input.declaration input.code)

/-- An application-capable reader must use the program code map and
the same answer environment for all its checked and external closure calls. -/
def NestedAccess (input : Closing.Input) (plan : StaticPlan) (names : List (Name × String))
    (key : Name × String) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (program : CheckedProgram)
    (asked : List Contract.Entry) (file : CheckedTable.File input) (externs : Source.Model.Externs)
    (answers : Source.Model.ForeignAnswers) (built : List Name) :
    Prop :=
  ∀ base : MpzGhost → Runtime.Interface, RouteRuntime program base externs asked →
    ∀ other : Name → Value,
      LiveRoot.Runs (codePointerMap input.program (input.resolved.context input.runtime) other)
        input plan names key members pointers true
        (PersistentRef.Scheduled.nestedGraphs file answers base
          (codePointerMap input.program (input.resolved.context input.runtime) other) built)

/-- The same callback obligation follows the complete ordered startup. -/
def NestedAccessAfter (input : Closing.Input) (plan : StaticPlan) (names : List (Name × String))
    (key : Name × String) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (program : CheckedProgram)
    (asked : List Contract.Entry) (file : CheckedTable.File input) (externs : Source.Model.Externs)
    (answers : Source.Model.ForeignAnswers) (built : List Name)
    (all : List Closing.Input) (units : List CellUnit) (order : InitializerOrder)
    (inits : List (Name × Clight.Ident)) (arities : CellUnit → GlobalInfo)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (layout : RouteNeeds) : Prop :=
  ∀ base : MpzGhost → Runtime.Interface, RouteRuntime program base externs asked →
    ∀ other : Name → Value,
      LiveRoot.Ordered (codePointerMap input.program (input.resolved.context input.runtime) other)
        input plan names key all units order inits arities members pointers cells
        Program.GeneratedMainInlineHeader.identifiers.projection base layout true
        (PersistentRef.Scheduled.nestedGraphs file answers base
          (codePointerMap input.program (input.resolved.context input.runtime) other) built)

/-- The initializer and nullary reader share one program, code map,
list of declarations, and pair of tables. The reader may use fewer
foreign operations than its initializers. -/
def Published (input : Closing.Input) (plan : StaticPlan) (names : List (Name × String))
    (all : List Closing.Input) (units : List CellUnit) (order : InitializerOrder)
    (inits : List (Name × Clight.Ident)) (arities : CellUnit → GlobalInfo)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (layout : RouteNeeds)
    (program : CheckedProgram) (fn : Clight.Function) (decl : Decl .impure)
    (body : Code .impure) (asked : List Contract.Entry) (need : RouteNeeds)
    (smallTags : Bool) (externs localCalls : Source.Model.Externs) : Prop :=
  ∀ base : MpzGhost → Runtime.Interface, RouteRuntime program base externs asked →
    ∀ other : Name → Value,
      CellPublication.Runs (codePointerMap input.program input.directContext other)
        input plan names all units order inits arities members pointers cells
        Program.GeneratedMainInlineHeader.identifiers.projection base layout
        (CellPublication.Returns need (codePointerMap input.program input.directContext other)
          program (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
          (fun value => CertiLean.Runtime.Primitives.closeCalls
            (members.map Closing.Input.declaration)
            ((Source.Model.routePrims localCalls smallTags).withWarmCells
              (Closing.tablesStored pointers cells value))) fn decl body)

/-- If there is a foreign answer binder, it must appear exactly in
the table of externs. A claim with fixed answers is out of scope. -/
private def answers? (type : Expr) (template : Template) (index : Nat) :
    Option (Array Expr × Bool × Expr) := do
  let .forallE _ domain body _ := type.consumeMData | none
  let tables := domain.isConstOf ``Source.Model.ForeignAnswers
  let args ← template.instance? (if tables then body else type)
  let expected := if tables then mkApp (mkConst ``Source.Model.Externs.tables) (.bvar 0)
    else mkConst ``Source.Model.Externs.none
  guard (args[index]? == some expected)
  return (args, tables, expected)

/-- A direct reader has exactly one externs field. -/
private def direct? (type : Expr) : Option (Array Expr × Bool) := do
  let (args, tables, _) ← answers? type (template% Direct) 13
  guard (args.zipIdx.all fun (arg, i) => i == 13 || !arg.hasLooseBVars)
  return (args, tables)

/-- The initializer list and its execution order may also mention the foreign
answers. Check that only the externs fields use this binder and that they
use the same table as the reader. -/
private def ordered? (type : Expr) (template : Template) (run runtime : Nat)
    (reader? : Option Nat := none) (operations := false) : Option (Array Expr × Bool) := do
  let (args, tables, expected) ← answers? type template runtime
  let valid (arg : Expr) := arg == expected || arg.isConstOf ``Source.Model.Externs.none
  guard (args.zipIdx.all fun (arg, i) =>
    if reader? == some i then valid arg
    else (operations && (i == 10 || i == 11)) ||
      [run, run + 1, runtime].contains i || !arg.hasLooseBVars)
  let (_, units) ← (← args[run]?).listLit?
  let mut order ← args[run + 1]?
  for unit in units do
    guard (unit.isAppOfArity ``CellUnit.mk 7)
    guard (unit.getAppArgs.zipIdx.all fun (arg, i) =>
      if i == 5 then valid arg
      else !arg.hasLooseBVars)
    guard ((order.isAppOfArity ``InitializerOrder.assign 2 ||
      order.isAppOfArity ``InitializerOrder.fill 2) && order.getArg! 0 == unit)
    order := order.appArg!
  guard (order.isConstOf ``InitializerOrder.done)
  return (args, tables)

/-- Project the function, declaration and code from the very input
used by startup. Accept literal reader switches only. -/
private def reader? (env : Environment) (input program fn decl body names members pointers smallTags
    need : Expr) : Option Name := do
  let ns := (← input.constName?).modifyBase Name.getPrefix
  guard ((env.find? input.constName!).any (·.type.isConstOf ``Closing.Input))
  let field (expr : Expr) (name projection : Name) :=
    expr.isConstOf (ns ++ name) && unfoldNamed env expr == mkApp (mkConst projection) input
  guard (field program `program ``Closing.Input.program && field fn `function ``Closing.Input.function &&
    field decl `declaration ``Closing.Input.declaration && field body `code ``Closing.Input.code)
  guard (pointers.isConstOf (ns ++ `module_statics) &&
    names.listLit?.isSome && (← members.listLit?).2.head? == some input)
  let literal (expr : Expr) := expr.isConstOf ``Bool.true || expr.isConstOf ``Bool.false
  guard (literal smallTags && need.isAppOfArity ``RouteNeeds.mk 12 && need.getAppArgs.all literal)
  return ns

/-- Match the extra operation table to its checked input, runtime,
member list and pointer words. The theorem must certify that file. -/
private def accessFile? (env : Environment) (scheduled : Bool)
    (input program asked file names members pointers : Expr) :
    Option Name := do
  let ns := (← input.constName?).modifyBase Name.getPrefix
  let reader := ns ++ `persistent
  guard (input.isConstOf (ns ++ `input) && program.isConstOf (ns ++ `program) &&
    unfoldNamed env program == mkApp (mkConst ``Closing.Input.program) input &&
    pointers.isConstOf (ns ++ `module_statics) && names.listLit?.isSome &&
    file.isConstOf (reader ++ `checkedFile))
  let .defnInfo defn ← env.find? file.constName! | none
  let proof := if scheduled then `scheduled else `verified
  let .thmInfo checked ← env.find? (reader ++ proof) | none
  let expected := if scheduled then mkApp3 (mkConst ``PersistentRef.Scheduled.Valid) input file asked
    else mkApp4 (mkConst ``PersistentRef.Verified) input file input asked
  guard (checked.type == expected &&
    defn.type == mkApp (mkConst ``CheckedTable.File) input &&
    defn.value.isAppOfArity ``CheckedTable.File.mk 11 && defn.value.getArg! 0 == input)
  let (_, actual) ← (defn.value.getArg! 1).listLit?
  let (_, expected) ← members.listLit?
  guard (expected.head? == some input && actual.length == expected.length &&
    (actual.zip expected).all fun (a, b) => unfoldNamed env a == unfoldNamed env b)
  let table := defn.value.getArg! 4
  guard (table.isAppOfArity ``BodyModule.mk 5 &&
    unfoldNamed env (table.getArg! 3) == unfoldNamed env pointers)
  let config := defn.value.getArg! 5
  let literal (x : Expr) := x.isConstOf ``Bool.true || x.isConstOf ``Bool.false
  guard (config.isAppOfArity ``RouteConfig.mk 2 && config.appArg!.isConstOf ``Bool.false &&
    (config.getArg! 0).isAppOfArity ``RouteNeeds.mk 12 && (config.getArg! 0).getAppArgs.all literal &&
    literal (defn.value.getArg! 6))
  return ns

/-- Check the startup tables, storage switches and literal execution
order, giving the actual number of initializer runs in the report. -/
private def steps? (ns : Name) (all units inits cells layout : Expr) : Option String := do
  guard (all.isConstOf (ns ++ `once_members) && inits.isConstOf (ns ++ `once_inits) &&
    cells.isConstOf (ns ++ `cells))
  let (_, stores) ← units.listLit?
  guard (layout.isAppOfArity ``RouteConfig.toRouteNeeds 1)
  let config := layout.appArg!
  let literal (x : Expr) := x.isConstOf ``Bool.true || x.isConstOf ``Bool.false
  guard (config.isAppOfArity ``RouteConfig.mk 2 && config.appArg!.isConstOf ``Bool.false &&
    (config.getArg! 0).isAppOfArity ``RouteNeeds.mk 12 && (config.getArg! 0).getAppArgs.all literal)
  return if stores.length = 1 then "one initializer" else s!"{stores.length} ordered initializers"

/-- The checked return and the extension graph use the same concrete
initialization. No additional mark or foreign result can be assumed. -/
private def published? (env : Environment) (type : Expr) :
    Option (Array String × String × ClaimMemories) := do
  let (args, tables) ← ordered? type (template% Published) 4 19 (some 20)
  let #[input, plan, names, all, units, _, inits, _, members, pointers, cells, layout, program, fn,
      decl, body, asked, need, smallTags, _, _] := args | none
  let ns ← reader? env input program fn decl body names members pointers smallTags need
  guard (plan.isConstOf (ns ++ `initializer_plan))
  let steps ← steps? ns all units inits cells layout
  let runtime : CountedRuntime :=
    { externs := tables, asked := (← Answers.contractNames? asked).map (·.replace "`" "") }
  let scope := runtime.scope ++ s!". Starting in the program's initial memory, {steps} run in \
    the source and Clight. CellPublication.Mark and MemoryMark check any fresh thunk or reference \
    with a single owner and an already persistent child. The nullary reader returns in the resulting \
    memory. Its refinement also covers every HeapGraph.Extended over this state. There is no \
    guarantee of later thunk evaluation, reference access or concurrent mutation."
  return (#[], scope, .reached (.graph "HeapGraph.Extended" #[routeTiePremise, warmPremise]))

/-- Read only a concrete supplier proved for the reader's very same
name and symbol. The operation, moduli and number of initializer runs
come from the checked supplier data. -/
private def supplier? (env : Environment) (file key : Expr) : Option String := do
  let fileName ← file.constName?
  let ns := fileName.modifyBase Name.getPrefix
  guard (fileName == ns ++ `supplier)
  let .defnInfo definition ← env.find? fileName | none
  guard (definition.type.isConstOf ``IOPublication.Supplier &&
    definition.value.isAppOfArity ``IOPublication.Supplier.mk 18)
  let .thmInfo check ← env.find? (ns ++ `established) | none
  guard (check.type == mkApp2 (mkConst ``IOPublication.Supplier.Checked) file key)
  let args := definition.value.getAppArgs
  guard (args[0]!.isConstOf (ns ++ `input) && args[4]!.isConstOf (ns ++ `initializer_plan))
  guard (args[6]!.isConstOf (ns ++ `supplier_units) && args[7]!.isConstOf (ns ++ `supplier_order))
  let .defnInfo seq ← env.find? (ns ++ `supplier_units) | none
  let .lam _ table units _ := seq.value | none
  guard (table.isConstOf ``Source.Model.ForeignAnswers)
  let (_, initializers) ← units.listLit?
  let op := args[13]!
  guard (op.isAppOfArity ``IOPublication.atIndex 2)
  let .lit (.natVal row) := op.getArg! 0 | none
  let operation ← Source.Model.foreignCalls[row]?
  let .lit (.natVal first) := args[14]! | none
  let .lit (.natVal second) := args[15]! | none
  let runtime : CountedRuntime :=
    { externs := true, asked := (← Answers.contractNames? args[1]!).map (·.replace "`" "") }
  return s!" The registered supplier is checked separately at {runtime.plainScope}, with its own \
    answer relation. From its initial memory the proof runs {initializers.length} prerequisites \
    and the supplier in the source and Clight. Each admitted eight-byte reply to {operation.name} \
    with capacity between 8 and 2^64 - 25 and little-endian value n below 2^63 gives a fresh \
    reference with fields n % {first} + 1 \
    and (n / {first}) % {second} + 1. The proof checks the supplier's slot store, persistent \
    marks and wrapper release as memory operations, then rebuilds those fields in the reader. \
    Every admitted IO error that fits returns before publication. No answer or successful launch is assumed. \
    This does not execute the entire module initializer in Clight."

/-- Recover the exact embedded graph statement with its original
binders. Its recognition still checks every reader argument below. -/
private def underlying? (env : Environment) (type : Expr) :
    Option (Expr × Bool × Option String) := do
  let tail := type.consumeMData.getForallBody.consumeMData
  let args := tail.getAppArgs
  let (head, owns, supplied) ←
    if tail.isAppOfArity ``IOPublication.Supplier.Runs 10 then
      pure (``LiveRoot.Runs, false, true)
    else if tail.isAppOfArity ``IOPublication.Supplier.Ordered 19 then
      pure (``LiveRoot.Ordered, false, true)
    else if tail.isAppOfArity ``IOPublication.Supplier.Defined 10 then
      pure (``LiveRoot.Runs, true, true)
    else if tail.isAppOfArity ``IOPublication.Supplier.DefinedAfter 19 then
      pure (``LiveRoot.Ordered, true, true)
    else if tail.isAppOfArity ``LiveRoot.Origin.Runs 10 then
      pure (``LiveRoot.Runs, true, false)
    else if tail.isAppOfArity ``LiveRoot.Origin.Ordered 19 then
      pure (``LiveRoot.Ordered, true, false)
    else return (type, false, none)
  let supply ← if supplied then pure (some (← supplier? env args[0]! args[5]!)) else do
      guard (args[0]!.isConstOf ``LiveRoot.Origin.defined)
      pure none
  let body := mkAppN (mkConst head) (args.extract 1 args.size)
  return (type.replace fun e => if e == tail then some body else none, owns, supply)

/-- The noninterleaved action table is the actual source of the
conclusion. Its location distinguishes it from an initializer argument. -/
private def persistentAccess (tail : Expr) : Bool :=
  tail.isApp && tail.appArg!.isAppOfArity ``AfterCells.graphs 8 &&
    (tail.appArg!.getArg! 4).isAppOfArity ``PersistentRef.prims 2

/-- The scheduled postcondition must appear as the actual reader.
The shape alone never replaces the template and file checks. -/
def scheduled (tail : Expr) : Bool :=
  tail.isApp && (tail.appArg!.isAppOfArity ``PersistentRef.Scheduled.nestedGraphs 6 ||
    (tail.appArg!.isAppOfArity ``AfterCells.graphs 8 &&
      (tail.appArg!.getArg! 4).isAppOfArity ``PersistentRef.Scheduled.prims 3))

/-- Only the original direct pair and the scheduled pair at the same
foreign answer binder qualify. A fixed scheduler does not qualify. -/
private def operations? (type : Expr) (initialized nested full : Bool) :
    Option (Array Expr × Bool) := do
  let (args, tables) ← if initialized then
      ordered? type (if nested then template% NestedAccessAfter else template% AccessAfter)
        13 9 (operations := true)
    else do
      let (args, tables, _) ← answers? type
        (if nested then template% NestedAccess else template% Access) 9
      pure (args, tables)
  guard (tables && (args.extract 0 9).all (!·.hasLooseBVars))
  let file ← args[8]?
  let input ← args[0]?
  let first ← args[10]?
  let second ← args[11]?
  if nested then
    guard (full && first == .bvar 0 && !second.hasLooseBVars &&
      (← second.listLit?).2.all (·.name?.isSome))
  else if full then
    guard (first == mkApp (mkConst ``PersistentRef.Scheduled.runtime) (.bvar 0) &&
      second == mkApp3 (mkConst ``PersistentRef.Scheduled.prims) input file (.bvar 0))
  else
    guard (first.isConstOf ``PersistentRef.accessBase &&
      second == mkApp2 (mkConst ``PersistentRef.prims) input file)
  return (args, tables)

/-- Application through an unchecked closure needs the slot invariant,
including the right to write each represented reference after the call. -/
def scheduledPremise : String :=
  "ArgumentClosuresRun calls (at each finite nesting depth, calls preserve caller locals and \
    return objects. Each call outside the checked list of partially applied functions needs \
    a run in the same C file preserving the warm frame and the writable payload words of \
    all full persistent references, PersistentRef.Slots)"

/-- Recognize only a reader at its own program projections and checked
literal switches. A runtime binder or a callback condition cannot be fixed. -/
def form? (env : Environment) (type : Expr) : Option (Array String × String × ClaimMemories) := do
  let (type, owns, supply?) ← underlying? env type
  let tail := type.consumeMData.getForallBody.consumeMData
  if tail.isAppOfArity ``CellPublication.Runs 16 then return ← published? env type
  let initialized := tail.isAppOfArity ``LiveRoot.Ordered 18
  guard (initialized || tail.isAppOfArity ``LiveRoot.Runs 9)
  let full := scheduled tail
  let nested := tail.appArg!.isAppOfArity ``AfterCells.closureGraphs 16 ||
    tail.appArg!.isAppOfArity ``PersistentRef.Scheduled.nestedGraphs 6
  let live := full || persistentAccess tail
  let (args, externs) ← if live then operations? type initialized nested full
    else if initialized then
      if nested then ordered? type (template% Initialized) 17 23
      else ordered? type (template% InitializedDirect) 16 22 (some 13)
    else do
      let template := if nested then template% Nested else template% Plain
      match template.instance? type with
      | some args => some (args, true)
      | none => direct? type
  let #[input, plan, names, key, members, pointers] := args.extract 0 6 | none
  let (ns, access, asked, index) ← if live then do
      let #[program, asked, file] := args.extract 6 9 | none
      let ns ← accessFile? env full input program asked file names members pointers
      guard externs
      pure (ns, mkConst ``Bool.true, asked, 12)
    else do
      let #[access, program, fn, decl, body, asked, need, _, smallTags] := args.extract 6 15 | none
      let ns ← reader? env input program fn decl body names members pointers smallTags need
      pure (ns, access, asked, if nested then 16 else 15)
  guard (plan.isConstOf (ns ++ if initialized then `initializer_plan else `static_plan))
  guard (access.isConstOf ``Bool.true || access.isConstOf ``Bool.false)
  guard (key.isAppOfArity ``Prod.mk 4)
  let name ← (key.getArg! 2).name?
  let .lit (.strVal symbol) := key.appArg!.consumeMData | none
  let runtime : CountedRuntime :=
    { nested, externs, asked := (← Answers.contractNames? asked).map (·.replace "`" "") }
  let startup ← if initialized then do
      let #[all, units, _, inits, _, cells, layout] := args.extract index (index + 7) | none
      let steps ← steps? ns all units inits cells layout
      if owns then pure s!" The source replay and the Clight execution cover {steps}. \
        The slot retains its contents and permissions through these calls."
      else pure s!" The source replay and the Clight execution cover {steps} on the original file. \
        The import block is untouched and is then supplied from the checked link. \
        All other blocks retain their contents and permissions."
    else pure ""
  let limit := if full then
    " The reader covers every returning source execution under the counted runtime tables. \
      It extends the Clight runtime with checked get and swap contracts for scheduled \
      accesses to persistent references, preserving their writable payload words. A get \
      retains the object. A swap marks the replacement shared and returns the old object. \
      Both admit every change permitted before and after the operation. Change.Step requires \
      a shared count for a write by another thread, so it excludes competing writes to a \
      zero-count receiver."
    else if live then
    " The reader uses the checked noninterleaved reference table. A get retains the old \
      value. A swap marks the replacement shared and returns the old value. These actions \
      require a full persistent receiver. The proof preserves its writable payload word \
      and adds the direct get and swap contracts to the runtime. It makes no claim about \
      interleavings at these operations."
    else if access.isConstOf ``Bool.true then
    " This reader includes a direct reference operation. The source model has no get, swap, \
      take or put step on a persistent receiver, even with intervening thread actions. \
      This claim covers only terminating paths admitted by those operations."
    else " The checked bodies contain no direct reference access."
  let pointer := if owns then
      s!". The original initial memory of the reader provides an eight-byte writable slot \
        for {name} ({symbol})."
    else s!". The external pointer {name} ({symbol}) is linked to an eight-byte definition."
  let base := if live && !full then
      "Every relation of foreign answers and " ++ runtime.plainScope
    else runtime.scope
  let scope := base ++ pointer ++ s!"{startup} For each persistent root or child of a fresh \
    reference, the proof constructs the target heap, performs the pointer store and covers \
    every HeapGraph.Extended over that state." ++ supply?.getD
      " It makes no claim about the supplier's initializer, its effects or termination." ++ limit
  let others := #[routeTiePremise, placedAtPremise] ++ (if initialized then #[warmPremise] else #[])
  let callback := if full then scheduledPremise else nestedClosuresPremise
  return (if nested then #[callback] else #[], scope,
    .reached (.graph "HeapGraph.Extended" others))

/-- A checked noninterleaved reader retains the standard contracts in
the startup runtime. Their general scheduling description does not
apply to the two reference actions in the reader. -/
def answers (env : Environment) (type : Expr) (fixed : Bool) : String :=
  if !fixed && persistentAccess type.getForallBody.consumeMData && (form? env type).isSome then
    " The startup runtime retains the standard foreign contracts. Any such calls in startup \
      must return admitted answers with matching effects in Clight."
  else answersScope env type fixed

/-- Keep the ordinary step text and append the second case only at
the two borrowed operations of a recognized scheduled reader. -/
def extraDomain (env : Environment) (claim : Name) : Name → Option String :=
  let supplied := (env.find? claim).any fun info =>
    let tail := info.type.getForallBody.consumeMData
    scheduled tail && (form? env info.type).isSome
  fun name => do
    guard supplied
    let action ← if name == Source.Model.RefOp.get.name then
      some "get retains the old object by incrementing its reference count"
    else if name == Source.Model.RefOp.swap.name then
      some "swap marks the new object shared, installs it and returns the old object"
    else none
    return "PersistentRef.Step on the same arguments at a full uncounted reference, after " ++
      "the permitted changes before access, where " ++ action

end CertiLeanCertify.ImportScope
