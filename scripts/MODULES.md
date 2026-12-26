# Lean 4.37 modules

The 107 files in `scripts/modules.txt` use Lean modules. This includes 47 runtime files,
20 of them in `Runtime/RefCount`. Run this from the repository root to inspect the files
still needing conversion. Add `--write` to apply the changes. Replaying skips converted files.

```sh
python3 -IB scripts/modules.py --paths scripts/modules.txt
```

The script checks import closure and changes headers only. It exposes definition bodies for
kernel reduction. It marks elaboration code as meta and imports the private implementation
of upstream operations only where proofs use those definitions.

## Measurements

In a warm build of these 107 modules, changing the proof of `Positive.toNat_pos` rebuilt
only `CertiLean.CompCert.V318.Clight`. Its public artifact was byte-identical and its
private artifact changed. Writing the literal 1 as `Nat.succ 0` in `Positive.toNat`
rebuilt 14 modules. Restoring the original source restored both artifact hashes.

| Measurement | Plain | Modular |
| --- | ---: | ---: |
| Import time (s) | 2.510 | 2.186 |
| Peak RSS (KiB) | 1,482,900 | 848,996 |
| Kernel comparisons (ms) | 456.460 | 458.298 |
| `.olean` bytes | 90,423,704 | 30,467,648 |
| `.olean.private` bytes | 0 | 59,879,736 |
| `.olean.server` bytes | 0 | 1,435,216 |

Import time and peak RSS are medians of five imports of all 107 files in each mode.
Kernel time is the median of 20 trials after warm-up. Each checks 1,600 equalities
for `Positive.sameBits` at depths 1 through 80. The artifact sizes count each part
separately. Plain importers still depend on private artifacts and may rebuild on proof edits.

## Boundary

The mixed build includes 19 plain files directly above the converted set. In particular,
`EmitC.Upstream` stays plain. Its pinned declarations use Lean's private emitter monad.
A modular consumer loses the equality between the result of the pinned state constructor
and the exposed state type. The mixed build retains that equality and the proof of
`CertiLean.EmitC.OutputComposition.emitCForDeclsViaBridge_eq`.

Files whose public definitions depend on local private helpers also stay plain.
Examples include `Base.KernelForm` (`contributors`), `EmitC.Surface`
(`CType.structuralEq`) and `Runtime.Box` (`boxedScalarBytes`).
