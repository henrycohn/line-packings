module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block92
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch21
public import LinePackings.Certificates.Cases.Order12.SupportBatch22

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes92
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨6077, .support (SupportBatch21.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok47 (by rfl) (by rfl))⟩,
  ⟨6078, .support (SupportBatch21.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok47 (by rfl) (by rfl))⟩,
  ⟨6079, .support (SupportBatch21.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok48 (by rfl) (by rfl))⟩,
  ⟨6080, .support (SupportBatch21.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok48 (by rfl) (by rfl))⟩,
  ⟨6081, .support (SupportBatch21.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok48 (by rfl) (by rfl))⟩,
  ⟨6083, .support (SupportBatch21.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok48 (by rfl) (by rfl))⟩,
  ⟨6084, .support (SupportBatch21.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok49 (by rfl) (by rfl))⟩,
  ⟨6085, .support (SupportBatch21.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok49 (by rfl) (by rfl))⟩,
  ⟨6086, .support (SupportBatch21.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok49 (by rfl) (by rfl))⟩,
  ⟨6087, .support (SupportBatch21.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok49 (by rfl) (by rfl))⟩,
  ⟨6088, .support (SupportBatch22.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok0 (by rfl) (by rfl))⟩,
  ⟨6089, .support (SupportBatch22.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok0 (by rfl) (by rfl))⟩,
  ⟨6090, .support (SupportBatch22.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok0 (by rfl) (by rfl))⟩,
  ⟨6091, .support (SupportBatch22.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok0 (by rfl) (by rfl))⟩,
  ⟨6092, .support (SupportBatch22.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok1 (by rfl) (by rfl))⟩,
  ⟨6095, .support (SupportBatch22.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok1 (by rfl) (by rfl))⟩,
  ⟨6097, .support (SupportBatch22.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok2 (by rfl) (by rfl))⟩,
  ⟨6099, .support (SupportBatch22.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok2 (by rfl) (by rfl))⟩,
  ⟨6100, .support (SupportBatch22.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok2 (by rfl) (by rfl))⟩,
  ⟨6101, .support (SupportBatch22.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok2 (by rfl) (by rfl))⟩,
  ⟨6102, .support (SupportBatch22.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok3 (by rfl) (by rfl))⟩,
  ⟨6103, .support (SupportBatch22.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok3 (by rfl) (by rfl))⟩,
  ⟨6104, .positive (stress1Chunk_sound StressBatch1.ok10 6104 (by decide))⟩,
  ⟨6105, .support (SupportBatch22.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok3 (by rfl) (by rfl))⟩,
  ⟨6106, .positive (stress1Chunk_sound StressBatch1.ok10 6106 (by decide))⟩,
  ⟨6107, .support (SupportBatch22.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok3 (by rfl) (by rfl))⟩,
  ⟨6108, .positive (stress1Chunk_sound StressBatch1.ok10 6108 (by decide))⟩,
  ⟨6110, .support (SupportBatch22.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok4 (by rfl) (by rfl))⟩,
  ⟨6112, .support (SupportBatch22.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok4 (by rfl) (by rfl))⟩,
  ⟨6113, .support (SupportBatch22.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok4 (by rfl) (by rfl))⟩,
  ⟨6114, .support (SupportBatch22.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok5 (by rfl) (by rfl))⟩,
  ⟨6115, .support (SupportBatch22.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok5 (by rfl) (by rfl))⟩,
  ⟨6116, .support (SupportBatch22.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok5 (by rfl) (by rfl))⟩,
  ⟨6117, .support (SupportBatch22.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block92.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block92.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes92
