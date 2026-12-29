module
import all Init.System.IO
import all Init.System.ST
import all Lake.Build.Module
import CertiLean.Tactic.Axioms

/-!
# Lake's module output checks

These specifications preserve the order and short-circuiting of the actual
filesystem calls in Lake 4.37. No assumption about stable files is required.
-/

namespace CertiLean.Toolchain

open Lake System

/-- Paths probed for an unpacked module. Postponing code generation skips
the C and IR files, but a build with the LLVM backend still checks bitcode. -/
def requiredFiles (m : Module) (isModule skipIR : Bool) : List FilePath :=
  [m.oleanFile, m.ileanFile] ++
  (if Lean.Internal.hasLLVMBackend () then [m.bcFile] else []) ++
  (if isModule then [m.oleanServerFile, m.oleanPrivateFile] else []) ++
  (if skipIR then [] else m.cFile :: (if isModule then [m.irSigFile, m.irFile] else []))

/-- Lake probes exactly the required paths, stopping on the first failure. -/
theorem checkArtifactsExist_eq (m : Module) (isModule skipIR : Bool) :
    m.checkArtifactsExist isModule skipIR =
      (requiredFiles m isModule skipIR).allM FilePath.pathExists := by
  cases isModule <;> cases skipIR <;> cases h : Lean.Internal.hasLLVMBackend () <;>
    simp [Module.checkArtifactsExist, requiredFiles, h]

/-- A successful archive lookup suffices for this preliminary check. A failed lookup
leads to probing the individual outputs. -/
theorem moduleExists_eq (m : Module) (isModule skipIR : Bool) :
    m.checkExists isModule skipIR =
      (m.ltarFile.pathExists <||> (requiredFiles m isModule skipIR).allM FilePath.pathExists) := by
  rw [← checkArtifactsExist_eq]
  rfl

/-- Every lookup succeeds in the world left by the preceding lookup. -/
def FilesFound : List FilePath → ST.Internal.Void IO.RealWorld → Prop
  | [], _ => True
  | p :: ps, w => (p.pathExists w).val = true ∧ FilesFound ps (p.pathExists w).state

/-- Expose the world threaded through successive Boolean checks. -/
private theorem runBind (x : BaseIO Bool) (f : Bool → BaseIO Bool)
    (w : ST.Internal.Void IO.RealWorld) :
    (x >>= f) w = f (x w).val (x w).state := by
  change ST.bind x f w = _
  unfold ST.bind
  cases x w
  rfl

/-- Returning a branch result makes no further probe. -/
private theorem runPure (b : Bool) (w : ST.Internal.Void IO.RealWorld) :
    (pure b : BaseIO Bool) w = ⟨b, w⟩ := rfl

/-- The short-circuiting loop succeeds exactly when every lookup succeeds in order. -/
private theorem allFiles_iff (ps : List FilePath) (w : ST.Internal.Void IO.RealWorld) :
    (ps.allM FilePath.pathExists w).val = true ↔ FilesFound ps w := by
  induction ps generalizing w with
  | nil => simp [FilesFound, runPure]
  | cons p ps ih =>
    cases h : p.pathExists w with
    | mk found w' =>
      cases found <;> simp [FilesFound, runBind, h, runPure, ih]

/-- Lake accepts an unpacked module exactly when all its required probes succeed. -/
theorem checkArtifactsExist_iff (m : Module) (isModule skipIR : Bool)
    (w : ST.Internal.Void IO.RealWorld) :
    (m.checkArtifactsExist isModule skipIR w).val = true ↔
      FilesFound (requiredFiles m isModule skipIR) w := by
  rw [checkArtifactsExist_eq, allFiles_iff]

/-- The module check accepts a reported archive even when unpacked artifacts are
absent. On an archive miss, every required lookup must succeed in order. -/
theorem moduleExists_iff (m : Module) (isModule skipIR : Bool)
    (w : ST.Internal.Void IO.RealWorld) :
    (m.checkExists isModule skipIR w).val = true ↔
      (m.ltarFile.pathExists w).val = true ∨
      FilesFound (requiredFiles m isModule skipIR) (m.ltarFile.pathExists w).state := by
  rw [moduleExists_eq]
  have boolId (b : Bool) : toBool b = b := rfl
  cases h : m.ltarFile.pathExists w with
  | mk found w' =>
    cases found <;> simp [orM, runBind, h, boolId, runPure, allFiles_iff]

#assert_axioms checkArtifactsExist_eq moduleExists_eq checkArtifactsExist_iff moduleExists_iff

end CertiLean.Toolchain
