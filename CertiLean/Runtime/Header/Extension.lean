/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Clight1

/-!
# Header boundary certificates under definition inclusion

A boundary certificate states that the definitions of a header boundary contain given runtime
functions, as internal Clight bodies or as external declarations of a given ABI. Such a certificate
only uses membership, so it carries over to every header whose definitions include those of the
original one:

* `RuntimeHeaderClight.ExternalBoundaryCertificate.mono`: the certificate of one external
  declaration;
* `Clight1.LiteralRuntimeHeader.BoundaryCertificate.mono`: the certificate of the Clight1 literal
  helpers, with the internal `lean_box`, `lean_usize_to_nat` and `lean_unsigned_to_nat` and the
  external `lean_cstr_to_nat`, `lean_mk_string_unchecked` and `lean_big_usize_to_nat`.
-/

@[expose] public section

namespace CertiLean.EmitC

/-- An external declaration keeps its identifier and ABI when all base definitions are retained. -/
def RuntimeHeaderClight.ExternalBoundaryCertificate.mono {context : ToClight.Context}
    {base header : Program.HeaderBoundary} {spec : RuntimeHeaderClight.ExternalSpec}
    (certificate : RuntimeHeaderClight.ExternalBoundaryCertificate context base spec)
    (includes : base.definitions ⊆ header.definitions) :
    RuntimeHeaderClight.ExternalBoundaryCertificate context header spec :=
  { certificate with member := includes certificate.member }

/-- The Clight1 literal helpers retain their complete boundary, including the internal `lean_box`,
under definition inclusion. This does not require assumptions on the runtime. -/
def Clight1.LiteralRuntimeHeader.BoundaryCertificate.mono {context : ToClight.Context}
    {base header : Program.HeaderBoundary} (certificate : Clight1.LiteralRuntimeHeader.BoundaryCertificate context base)
    (includes : base.definitions ⊆ header.definitions) : Clight1.LiteralRuntimeHeader.BoundaryCertificate context header where
  inline := { certificate.inline with
    boxMember := includes certificate.inline.boxMember
    usizeToNatMember := includes certificate.inline.usizeToNatMember
    unsignedToNatMember := includes certificate.inline.unsignedToNatMember }
  external := {
    cstrToNat := certificate.external.cstrToNat.mono includes
    mkStringUnchecked := certificate.external.mkStringUnchecked.mono includes
    bigUSizeToNat := certificate.external.bigUSizeToNat.mono includes }

end CertiLean.EmitC
