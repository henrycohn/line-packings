module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block59
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch6

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes59
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨4440, .support (SupportBatch6.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok34 (by rfl) (by rfl))⟩,
  ⟨4441, .support (SupportBatch6.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok35 (by rfl) (by rfl))⟩,
  ⟨4443, .support (SupportBatch6.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok35 (by rfl) (by rfl))⟩,
  ⟨4444, .support (SupportBatch6.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok35 (by rfl) (by rfl))⟩,
  ⟨4445, .support (SupportBatch6.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok35 (by rfl) (by rfl))⟩,
  ⟨4447, .support (SupportBatch6.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok36 (by rfl) (by rfl))⟩,
  ⟨4448, .support (SupportBatch6.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok36 (by rfl) (by rfl))⟩,
  ⟨4455, .support (SupportBatch6.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok36 (by rfl) (by rfl))⟩,
  ⟨4460, .support (SupportBatch6.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok36 (by rfl) (by rfl))⟩,
  ⟨4462, .support (SupportBatch6.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok37 (by rfl) (by rfl))⟩,
  ⟨4463, .support (SupportBatch6.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok37 (by rfl) (by rfl))⟩,
  ⟨4464, .support (SupportBatch6.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok37 (by rfl) (by rfl))⟩,
  ⟨4465, .support (SupportBatch6.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok37 (by rfl) (by rfl))⟩,
  ⟨4466, .support (SupportBatch6.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok38 (by rfl) (by rfl))⟩,
  ⟨4467, .support (SupportBatch6.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok38 (by rfl) (by rfl))⟩,
  ⟨4468, .support (SupportBatch6.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok38 (by rfl) (by rfl))⟩,
  ⟨4469, .positive (stress1Chunk_sound StressBatch0.ok12 4469 (by decide))⟩,
  ⟨4470, .support (SupportBatch6.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok38 (by rfl) (by rfl))⟩,
  ⟨4471, .support (SupportBatch6.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok39 (by rfl) (by rfl))⟩,
  ⟨4472, .support (SupportBatch6.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok39 (by rfl) (by rfl))⟩,
  ⟨4475, .positive (stress1Chunk_sound StressBatch0.ok12 4475 (by decide))⟩]

theorem accepted : ∀ r ∈ Block59.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block59.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes59
