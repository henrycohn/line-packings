module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block49
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch5

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes49
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨3987, .support (SupportBatch5.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok36 (by rfl) (by rfl))⟩,
  ⟨3991, .support (SupportBatch5.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok36 (by rfl) (by rfl))⟩,
  ⟨3993, .support (SupportBatch5.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok36 (by rfl) (by rfl))⟩,
  ⟨3994, .support (SupportBatch5.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok37 (by rfl) (by rfl))⟩,
  ⟨3995, .support (SupportBatch5.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok37 (by rfl) (by rfl))⟩,
  ⟨3996, .support (SupportBatch5.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok37 (by rfl) (by rfl))⟩,
  ⟨3997, .support (SupportBatch5.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok37 (by rfl) (by rfl))⟩,
  ⟨3998, .positive (stress1Chunk_sound StressBatch0.ok11 3998 (by decide))⟩,
  ⟨3999, .support (SupportBatch5.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok38 (by rfl) (by rfl))⟩,
  ⟨4000, .support (SupportBatch5.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok38 (by rfl) (by rfl))⟩,
  ⟨4001, .support (SupportBatch5.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok38 (by rfl) (by rfl))⟩,
  ⟨4003, .support (SupportBatch5.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok38 (by rfl) (by rfl))⟩,
  ⟨4004, .positive (stress1Chunk_sound StressBatch0.ok11 4004 (by decide))⟩,
  ⟨4005, .support (SupportBatch5.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok39 (by rfl) (by rfl))⟩,
  ⟨4007, .support (SupportBatch5.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok39 (by rfl) (by rfl))⟩,
  ⟨4012, .support (SupportBatch5.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok39 (by rfl) (by rfl))⟩,
  ⟨4013, .support (SupportBatch5.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok40 (by rfl) (by rfl))⟩,
  ⟨4016, .support (SupportBatch5.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok40 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block49.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block49.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes49
