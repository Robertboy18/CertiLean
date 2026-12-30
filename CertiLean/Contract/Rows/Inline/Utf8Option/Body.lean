/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Option.Probe
public import CertiLean.Contract.Rows.Inline.Utf8Option.Storage
public import CertiLean.Contract.Rows.Inline.NewObjects
public import CertiLean.Runtime.Header.Box

/-!
# Optional UTF-8 lookup

`runtime/object.cpp` lines 2418–2435 first reject heap indices. The
remaining index check and core run as one internal function on a
tagged position. The redundant low-bit test in that function is
defined on every such input. The wrapper boxes a successful character
with the LP64 branch of `lean_box_uint32` and writes one object field.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Option

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr CType Statement defaultCallingConvention)
open CertiLean.EmitC ScalarClight InitializationHeaderClight
open CertiLean.Runtime.Header.Inline
open Utf8Position Utf8Get Utf8Get.Mode
open ObjectBody (object size t1 t2 t3 defined testScalar negated)

local notation "cName" => LP64ClightContext.sourceIdentifier

def absent : Statement :=
  .return (some (NatWord.boxed (.constInt 0 signedIntType)))

def makeSome : Statement :=
  .sequence (.call (some t3)
    (.variable (cName "lean_alloc_ctor")
      (.function [uint32Type, uint32Type, uint32Type] object defaultCallingConvention))
    [.constInt 1 uint32Type, .constInt 1 uint32Type, .constInt 0 uint32Type]) <|
  .sequence (.call none
    (.variable (cName "lean_ctor_set")
      (.function [object, uint32Type, object] .void defaultCallingConvention))
    [.tempVariable t3 object, .constInt 0 uint32Type,
      NatWord.boxed (.cast (temp t2) size)]) <|
  .return (some (.tempVariable t3 object))

def probeBody : Statement :=
  .sequence (.call (some t2)
    (.variable (cName probe.symbol) (functionType probe.code.function)) [source, position]) <|
  .ifThenElse (.binary .equal (temp t2) (.constInt 0xffffffff uint32Type)
    signedIntType) absent makeSome

def code : Code where
  symbol := "lean_string_utf8_get_opt"
  function := {
    returnType := object
    callingConvention := defaultCallingConvention
    parameters := params
    variables := []
    temporaries := [(t1, uint8Type), (t2, uint32Type), (t3, object)]
    body := .sequence (testScalar t1 position) <|
      .ifThenElse (negated t1) absent probeBody }
  callees := [Inline.isScalar, defined probe.symbol probe.code.function,
    (cName "lean_alloc_ctor", .function (allocCtorFundef LP64ClightContext.context)),
    (cName "lean_ctor_set", .function (ctorSetFundef LP64ClightContext.context))]
  fields := probe.code.fields

theorem probe_in {p : CheckedProgram} (within : code.In p) : probe.code.In p := by
  refine ⟨within.nodup, ?_, within.offsets, within.sizes⟩
  intro defn h
  obtain rfl := List.mem_singleton.mp h
  exact within.callee (.tail _ (.head _))

end CertiLean.Tactic.Header.Inline.Utf8Option
