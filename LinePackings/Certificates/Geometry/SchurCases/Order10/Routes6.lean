module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block6
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch0

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes6
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨445, .support (SupportBatch0.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok36 (by rfl) (by rfl))⟩,
  ⟨447, .support (SupportBatch0.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok36 (by rfl) (by rfl))⟩,
  ⟨448, .positive (stress1Chunk_sound StressBatch0.ok2 448 (by decide))⟩,
  ⟨449, .support (SupportBatch0.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok37 (by rfl) (by rfl))⟩,
  ⟨450, .support (SupportBatch0.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok37 (by rfl) (by rfl))⟩,
  ⟨452, .support (SupportBatch0.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok37 (by rfl) (by rfl))⟩,
  ⟨458, .support (SupportBatch0.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok38 (by rfl) (by rfl))⟩,
  ⟨459, .support (SupportBatch0.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok38 (by rfl) (by rfl))⟩,
  ⟨461, .support (SupportBatch0.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok38 (by rfl) (by rfl))⟩,
  ⟨462, .positive (stress1Chunk_sound StressBatch0.ok2 462 (by decide))⟩,
  ⟨463, .support (SupportBatch0.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok39 (by rfl) (by rfl))⟩,
  ⟨464, .support (SupportBatch0.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok39 (by rfl) (by rfl))⟩,
  ⟨465, .support (SupportBatch0.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok39 (by rfl) (by rfl))⟩,
  ⟨494, .support (SupportBatch0.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok39 (by rfl) (by rfl))⟩,
  ⟨495, .support (SupportBatch0.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok40 (by rfl) (by rfl))⟩,
  ⟨496, .positive (stress1Chunk_sound StressBatch0.ok2 496 (by decide))⟩,
  ⟨497, .support (SupportBatch0.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok40 (by rfl) (by rfl))⟩,
  ⟨498, .positive (stress1Chunk_sound StressBatch0.ok3 498 (by decide))⟩,
  ⟨499, .support (SupportBatch0.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok40 (by rfl) (by rfl))⟩,
  ⟨500, .support (SupportBatch0.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok40 (by rfl) (by rfl))⟩,
  ⟨501, .support (SupportBatch0.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok41 (by rfl) (by rfl))⟩,
  ⟨502, .positive (stress1Chunk_sound StressBatch0.ok3 502 (by decide))⟩,
  ⟨503, .positive (stress1Chunk_sound StressBatch0.ok3 503 (by decide))⟩,
  ⟨504, .support (SupportBatch0.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok41 (by rfl) (by rfl))⟩,
  ⟨505, .support (SupportBatch0.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok41 (by rfl) (by rfl))⟩,
  ⟨506, .support (SupportBatch0.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok41 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block6.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block6.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes6
