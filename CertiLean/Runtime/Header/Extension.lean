/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Clight1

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
