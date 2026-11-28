module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block207
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch44

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes207
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12143, .support (SupportBatch44.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok38 (by rfl) (by rfl))⟩,
  ⟨12144, .support (SupportBatch44.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok38 (by rfl) (by rfl))⟩,
  ⟨12145, .support (SupportBatch44.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok38 (by rfl) (by rfl))⟩,
  ⟨12146, .positive (stress1Chunk_sound StressBatch2.ok11 12146 (by decide))⟩,
  ⟨12147, .support (SupportBatch44.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok38 (by rfl) (by rfl))⟩,
  ⟨12148, .support (SupportBatch44.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok39 (by rfl) (by rfl))⟩,
  ⟨12149, .support (SupportBatch44.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok39 (by rfl) (by rfl))⟩,
  ⟨12150, .support (SupportBatch44.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok39 (by rfl) (by rfl))⟩,
  ⟨12151, .positive (stress1Chunk_sound StressBatch2.ok11 12151 (by decide))⟩,
  ⟨12152, .support (SupportBatch44.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok39 (by rfl) (by rfl))⟩,
  ⟨12153, .support (SupportBatch44.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok40 (by rfl) (by rfl))⟩,
  ⟨12154, .support (SupportBatch44.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok40 (by rfl) (by rfl))⟩,
  ⟨12156, .support (SupportBatch44.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok40 (by rfl) (by rfl))⟩,
  ⟨12158, .support (SupportBatch44.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok41 (by rfl) (by rfl))⟩,
  ⟨12159, .support (SupportBatch44.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok41 (by rfl) (by rfl))⟩,
  ⟨12160, .support (SupportBatch44.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok41 (by rfl) (by rfl))⟩,
  ⟨12161, .support (SupportBatch44.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok42 (by rfl) (by rfl))⟩,
  ⟨12162, .support (SupportBatch44.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok42 (by rfl) (by rfl))⟩,
  ⟨12163, .support (SupportBatch44.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok42 (by rfl) (by rfl))⟩,
  ⟨12164, .support (SupportBatch44.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok42 (by rfl) (by rfl))⟩,
  ⟨12165, .positive (stress1Chunk_sound StressBatch2.ok11 12165 (by decide))⟩,
  ⟨12166, .support (SupportBatch44.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok43 (by rfl) (by rfl))⟩,
  ⟨12167, .support (SupportBatch44.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok43 (by rfl) (by rfl))⟩,
  ⟨12169, .support (SupportBatch44.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok43 (by rfl) (by rfl))⟩,
  ⟨12170, .support (SupportBatch44.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok43 (by rfl) (by rfl))⟩,
  ⟨12171, .support (SupportBatch44.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok44 (by rfl) (by rfl))⟩,
  ⟨12172, .support (SupportBatch44.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok44 (by rfl) (by rfl))⟩,
  ⟨12173, .support (SupportBatch44.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok44 (by rfl) (by rfl))⟩,
  ⟨12174, .support (SupportBatch44.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok44 (by rfl) (by rfl))⟩,
  ⟨12175, .support (SupportBatch44.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok45 (by rfl) (by rfl))⟩,
  ⟨12176, .support (SupportBatch44.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok45 (by rfl) (by rfl))⟩,
  ⟨12177, .support (SupportBatch44.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok45 (by rfl) (by rfl))⟩,
  ⟨12178, .positive (stress1Chunk_sound StressBatch2.ok11 12178 (by decide))⟩,
  ⟨12179, .support (SupportBatch44.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok45 (by rfl) (by rfl))⟩,
  ⟨12180, .support (SupportBatch44.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok46 (by rfl) (by rfl))⟩,
  ⟨12181, .support (SupportBatch44.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok46 (by rfl) (by rfl))⟩,
  ⟨12182, .support (SupportBatch44.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok46 (by rfl) (by rfl))⟩,
  ⟨12183, .support (SupportBatch44.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok46 (by rfl) (by rfl))⟩,
  ⟨12185, .support (SupportBatch44.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok47 (by rfl) (by rfl))⟩,
  ⟨12186, .support (SupportBatch44.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok47 (by rfl) (by rfl))⟩,
  ⟨12187, .support (SupportBatch44.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok47 (by rfl) (by rfl))⟩,
  ⟨12188, .support (SupportBatch44.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok48 (by rfl) (by rfl))⟩,
  ⟨12189, .support (SupportBatch44.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok48 (by rfl) (by rfl))⟩,
  ⟨12191, .support (SupportBatch44.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok48 (by rfl) (by rfl))⟩,
  ⟨12192, .support (SupportBatch44.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok48 (by rfl) (by rfl))⟩,
  ⟨12193, .support (SupportBatch44.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok49 (by rfl) (by rfl))⟩,
  ⟨12194, .support (SupportBatch44.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok49 (by rfl) (by rfl))⟩,
  ⟨12195, .support (SupportBatch44.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok49 (by rfl) (by rfl))⟩,
  ⟨12196, .support (SupportBatch44.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok49 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block207.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block207.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes207
