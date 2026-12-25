/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Object `cases` on a parameter with calls, through the shaped route on the module route

The module imports only `Init`. The Lean 4.35 compiler emits `someByteIfEmpty` and `boxIfNil` as
one object `cases` on a parameter whose arms call another function of the C file: `someByte`, a
constructor application on a scalar parameter, which the line route certifies by itself. The
shaped route (`Tactic.Certify.Shaped`) on the module route (`Module.shapedMembers`) evaluates them
under `Config.lp64InlineClosure`, certifies the body of `someByte` over the program of that header
in the module of the callees, and states `f.certified.refines` as `ShapedModuleCallRefines` over the
declaration of `someByte` (compiler IR → C refinement, with the premise `ParametersShaped`
at the entry). `boxIfNil` has a constructor alternative and a default alternative, for the other
seven constructors of `Std.Format`. `firstIfEmpty` calls `firstByte`, whose body reads the boxed
`UInt8` field of a pair and unboxes it: the shaped route takes that body as a member, the unbox by
`ShapedBodyReadyWith.unboxNarrow`, and certifies `firstIfEmpty` on the module route with the same
premises. `firstByte` itself stays not certified: the callee route, which takes a body alone,
leaves the projection as a hole.
-/

namespace CertiLeanTest.Certify.ObjectCasesModule

/-- `some` on a byte, a constructor application on a scalar parameter. -/
@[noinline]
def someByte (b : UInt8) : Option UInt8 := some b

/-- `someByte b` when a list of `Nat` is empty, and `none` otherwise: an arm of an object `cases`
on a parameter calls `someByte`. -/
def someByteIfEmpty (xs : List Nat) (b : UInt8) : Option UInt8 :=
  match xs with
  | [] => someByte b
  | _ :: _ => none

/-- `someByte b` when a format is `Std.Format.nil`, and `none` otherwise: a constructor
alternative that calls `someByte` and a default alternative. -/
def boxIfNil (f : Std.Format) (b : UInt8) : Option UInt8 :=
  match f with
  | .nil => someByte b
  | _ => none

/-- The second component of a pair, a field read. -/
@[noinline]
def firstByte (p : Nat × UInt8) : UInt8 := p.2

/-- `firstByte p` when a list of `Nat` is empty, and `0` otherwise: an arm calls `firstByte`,
whose body reads a field and unboxes it. -/
def firstIfEmpty (xs : List Nat) (p : Nat × UInt8) : UInt8 :=
  match xs with
  | [] => firstByte p
  | _ :: _ => 0

end CertiLeanTest.Certify.ObjectCasesModule
