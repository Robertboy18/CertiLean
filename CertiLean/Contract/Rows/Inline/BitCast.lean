/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Runtime.Header.Inline.Read

/-!
# Reinterpreting a scalar parameter

Clight1 puts parameters in memory. For an IEEE word and an unsigned
integer of the same width, the access permissions, alignment and bytes
written by parameter binding agree. This lets us lower a C++ bit cast
to a load at the target type from the address of the source parameter.
It is a Clight description of a copy of the bytes. In particular it
does not require a source-language rule about aliasing C++ pointers.
-/

@[expose] public section

namespace CertiLean.Runtime.Header.Inline.BitCast

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Laws
open CertiLean.EmitC ScalarClight

variable {program : CheckedProgram} {rt : Runtime.Interface}
  {src dst : Clight.CType} {x y : Concrete.Value}

/-- The two assignments have exactly the same effect at every address.
Each interpretation is a canonical value of a by-value type. -/
structure SameBytes (src : Clight.CType) (x : Concrete.Value)
    (dst : Clight.CType) (y : Concrete.Value) : Prop where
  source : byValue src = true
  input : Scalar.CanonicalFor src x
  target : byValue dst = true
  output : Scalar.CanonicalFor dst y
  same : ∀ (ce : CompositeEnvironment) (m : Memory.State) (b : Block) (o : Offset),
    Memory.assignLocation ce src m b o .full x = Memory.assignLocation ce dst m b o .full y

theorem SameBytes.symm (bytes : SameBytes src x dst y) : SameBytes dst y src x :=
  ⟨bytes.target, bytes.output, bytes.source, bytes.input,
    fun ce m b o => (bytes.same ce m b o).symm⟩

theorem double (w : UInt64) : SameBytes float64Type (.float w) uint64Type (.long w) :=
  ⟨rfl, trivial, rfl, trivial, fun _ _ _ _ => rfl⟩

theorem single (w : UInt32) : SameBytes float32Type (.single w) uint32Type (.int w) :=
  ⟨rfl, trivial, rfl, rfl, fun _ _ _ _ => rfl⟩

/-- Load at the target type from the address of a scalar parameter. -/
def read (name : Clight.Ident) (src dst : Clight.CType) : Clight.Expr :=
  .dereference (.cast (.addressOf (.variable name src) (.pointer src Clight.noAttr))
    (.pointer dst Clight.noAttr)) dst

/-- Both reads survive the stores of the remaining parameters. The
separation proof uses the distinct blocks assigned at function entry. -/
theorem SameBytes.bound (bytes : SameBytes src x dst y) {name : Clight.Ident}
    {frame stored m : Memory.State} {b : Block}
    {locals : LocalEnvironment (clightModel program rt)}
    {temps : TempEnvironment (clightModel program rt)}
    {ps : List (Clight.Ident × Clight.CType)} {args : List Concrete.Value}
    (separate : locals.BlocksInjective) (lookup : locals name = some (b, src))
    (store : (clightModel program rt).assign src frame b Offset.zero .full x stored)
    (tail : BindParameters (clightModel program rt) locals stored ps args m)
    (absent : name ∉ ps.map Prod.fst) :
    EvalExpr (clightModel program rt) locals temps m (.variable name src) x ∧
      EvalExpr (clightModel program rt) locals temps m (read name src dst) y := by
  have other : (clightModel program rt).assign dst frame b Offset.zero .full y stored := by
    change Memory.assignLocation program.composites dst frame b Offset.zero .full y = some stored
    exact (bytes.same program.composites frame b Offset.zero).symm.trans store
  have law := byValueAssignment program rt
  have first := law.byValueReadback (byValueType_of_byValue bytes.source)
    (castedValue_of_canonical bytes.input) store
  have second := law.byValueReadback (byValueType_of_byValue bytes.target)
    (castedValue_of_canonical bytes.output) other
  have disjoint := assignmentSeparation program rt
  exact ⟨.lvalue (.local lookup) (tail.preservesDereference disjoint separate lookup absent first),
    .lvalue (.dereference (.cast (.addressOf (.local lookup)) rfl))
      (tail.preservesDereference disjoint separate lookup absent second)⟩

/-- Binding a sole parameter makes both scalar reads available in the
same frame. The memory used for the load is the actual post-entry memory. -/
theorem SameBytes.evaluates (bytes : SameBytes src x dst y) {name : Clight.Ident}
    {fn : Clight.Function} {initial m : Memory.State}
    {locals : LocalEnvironment (clightModel program rt)}
    {temps : TempEnvironment (clightModel program rt)}
    (parameters : fn.parameters = [(name, src)])
    (entry : FunctionEntry1 (clightModel program rt) (allocator program rt)
      fn [x] initial locals temps m) :
    EvalExpr (clightModel program rt) locals temps m (.variable name src) x ∧
      EvalExpr (clightModel program rt) locals temps m (read name src dst) y := by
  have separate : locals.BlocksInjective := (functionEntryLocalBlocksInjective program rt) entry
  cases entry with
  | intro frame _ _ binding _ =>
    rw [parameters] at binding
    cases binding with
    | cons _ _ _ _ _ _ b _ _ lookup store tail =>
      exact bytes.bound separate lookup store tail (List.not_mem_nil)

/-- A single-argument function with no local declarations. -/
def unary (name : Clight.Ident) (src result : Clight.CType) (body : Clight.Statement) :
    Clight.Function where
  returnType := result
  callingConvention := Clight.defaultCallingConvention
  parameters := [(name, src)]
  variables := []
  temporaries := []
  body := body

/-- Enter the function and free its locals. The body may use either
view of the parameter and must return the stated result. -/
theorem SameBytes.computes (bytes : SameBytes src x dst y) {name : Clight.Ident}
    {result : Clight.CType} {body : Clight.Statement} {answer : Concrete.Value}
    (returns : ∀ locals temps m k,
      EvalExpr (clightModel program rt) locals temps m (.variable name src) x →
      EvalExpr (clightModel program rt) locals temps m (read name src dst) y →
      Reaches (Clight1FunctionEntry program rt) (unary name src result body) locals m k
        (.executing (unary name src result body) body k locals temps m) (.returned answer)) :
    Computes program rt (unary name src result body) [x] answer := by
  intro initial
  obtain ⟨locals, temps, m, entry⟩ := functionEntry_nonempty program rt
    (unary name src result body) [x] initial (List.pairwise_singleton _ _)
    (fun parameter member => by
      obtain rfl := List.mem_singleton.mp member
      exact byValueType_of_byValue bytes.source) rfl
  obtain ⟨original, converted⟩ := bytes.evaluates rfl entry
  obtain ⟨final, free, kept⟩ := Memory.functionEntry_freeLocals program rt entry
  refine ⟨final, kept, fun k => ?_⟩
  obtain ⟨_, steps⟩ := returns locals temps m k original converted final free
  exact ⟨_, Steps.internal_function _ _ _ _ _ _ _ _ _ entry steps⟩

end CertiLean.Runtime.Header.Inline.BitCast
