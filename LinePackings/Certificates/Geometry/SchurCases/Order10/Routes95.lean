module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block95
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch1
public import LinePackings.Certificates.Cases.Order10.SupportBatch10

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes95
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨13411, .positive (stress1Chunk_sound StressBatch1.ok1 13411 (by decide))⟩,
  ⟨13413, .positive (stress1Chunk_sound StressBatch1.ok2 13413 (by decide))⟩,
  ⟨13416, .positive (stress1Chunk_sound StressBatch1.ok2 13416 (by decide))⟩,
  ⟨13418, .support (SupportBatch10.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok47 (by rfl) (by rfl))⟩,
  ⟨13432, .positive (stress1Chunk_sound StressBatch1.ok2 13432 (by decide))⟩,
  ⟨13433, .positive (stress1Chunk_sound StressBatch1.ok2 13433 (by decide))⟩]

theorem accepted : ∀ r ∈ Block95.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block95.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes95
