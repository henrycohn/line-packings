module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block15
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch1

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes15
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨1416, .support (SupportBatch1.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok39 (by rfl) (by rfl))⟩,
  ⟨1421, .support (SupportBatch1.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok39 (by rfl) (by rfl))⟩,
  ⟨1443, .support (SupportBatch1.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok39 (by rfl) (by rfl))⟩,
  ⟨1445, .support (SupportBatch1.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok39 (by rfl) (by rfl))⟩,
  ⟨1446, .support (SupportBatch1.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok40 (by rfl) (by rfl))⟩,
  ⟨1447, .support (SupportBatch1.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok40 (by rfl) (by rfl))⟩,
  ⟨1448, .support (SupportBatch1.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok40 (by rfl) (by rfl))⟩,
  ⟨1449, .support (SupportBatch1.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok40 (by rfl) (by rfl))⟩,
  ⟨1451, .support (SupportBatch1.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok41 (by rfl) (by rfl))⟩,
  ⟨1452, .support (SupportBatch1.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok41 (by rfl) (by rfl))⟩,
  ⟨1453, .support (SupportBatch1.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok41 (by rfl) (by rfl))⟩,
  ⟨1459, .support (SupportBatch1.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok41 (by rfl) (by rfl))⟩,
  ⟨1468, .support (SupportBatch1.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok42 (by rfl) (by rfl))⟩,
  ⟨1472, .support (SupportBatch1.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok42 (by rfl) (by rfl))⟩,
  ⟨1477, .support (SupportBatch1.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok42 (by rfl) (by rfl))⟩,
  ⟨1484, .support (SupportBatch1.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok42 (by rfl) (by rfl))⟩,
  ⟨1485, .support (SupportBatch1.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok43 (by rfl) (by rfl))⟩,
  ⟨1513, .support (SupportBatch1.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok43 (by rfl) (by rfl))⟩,
  ⟨1514, .support (SupportBatch1.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok43 (by rfl) (by rfl))⟩,
  ⟨1515, .positive (stress1Chunk_sound StressBatch0.ok5 1515 (by decide))⟩,
  ⟨1516, .support (SupportBatch1.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok43 (by rfl) (by rfl))⟩,
  ⟨1517, .support (SupportBatch1.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok44 (by rfl) (by rfl))⟩,
  ⟨1518, .support (SupportBatch1.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok44 (by rfl) (by rfl))⟩,
  ⟨1519, .positive (stress1Chunk_sound StressBatch0.ok5 1519 (by decide))⟩,
  ⟨1522, .support (SupportBatch1.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok44 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block15.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block15.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes15
