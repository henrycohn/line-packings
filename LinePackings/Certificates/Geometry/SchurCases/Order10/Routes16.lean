module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block16
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch1

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes16
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨1523, .support (SupportBatch1.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok44 (by rfl) (by rfl))⟩,
  ⟨1524, .support (SupportBatch1.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok45 (by rfl) (by rfl))⟩,
  ⟨1525, .positive (stress1Chunk_sound StressBatch0.ok5 1525 (by decide))⟩,
  ⟨1527, .support (SupportBatch1.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok45 (by rfl) (by rfl))⟩,
  ⟨1528, .positive (stress1Chunk_sound StressBatch0.ok5 1528 (by decide))⟩,
  ⟨1529, .positive (stress1Chunk_sound StressBatch0.ok5 1529 (by decide))⟩,
  ⟨1531, .positive (stress1Chunk_sound StressBatch0.ok5 1531 (by decide))⟩,
  ⟨1533, .positive (stress1Chunk_sound StressBatch0.ok5 1533 (by decide))⟩,
  ⟨1535, .support (SupportBatch1.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok45 (by rfl) (by rfl))⟩,
  ⟨1536, .positive (stress1Chunk_sound StressBatch0.ok5 1536 (by decide))⟩,
  ⟨1543, .support (SupportBatch1.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok45 (by rfl) (by rfl))⟩,
  ⟨1544, .support (SupportBatch1.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok46 (by rfl) (by rfl))⟩,
  ⟨1546, .positive (stress1Chunk_sound StressBatch0.ok5 1546 (by decide))⟩,
  ⟨1547, .support (SupportBatch1.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok46 (by rfl) (by rfl))⟩,
  ⟨1548, .support (SupportBatch1.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok46 (by rfl) (by rfl))⟩,
  ⟨1549, .positive (stress1Chunk_sound StressBatch0.ok5 1549 (by decide))⟩,
  ⟨1550, .support (SupportBatch1.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok46 (by rfl) (by rfl))⟩,
  ⟨1552, .positive (stress1Chunk_sound StressBatch0.ok5 1552 (by decide))⟩,
  ⟨1553, .support (SupportBatch1.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok47 (by rfl) (by rfl))⟩,
  ⟨1554, .support (SupportBatch1.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok47 (by rfl) (by rfl))⟩,
  ⟨1555, .positive (stress1Chunk_sound StressBatch0.ok5 1555 (by decide))⟩,
  ⟨1556, .support (SupportBatch1.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok47 (by rfl) (by rfl))⟩,
  ⟨1563, .support (SupportBatch1.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok47 (by rfl) (by rfl))⟩,
  ⟨1564, .support (SupportBatch1.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok48 (by rfl) (by rfl))⟩,
  ⟨1566, .support (SupportBatch1.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok48 (by rfl) (by rfl))⟩,
  ⟨1567, .positive (stress1Chunk_sound StressBatch0.ok5 1567 (by decide))⟩,
  ⟨1569, .support (SupportBatch1.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok48 (by rfl) (by rfl))⟩,
  ⟨1570, .support (SupportBatch1.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok49 (by rfl) (by rfl))⟩,
  ⟨1572, .support (SupportBatch1.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok49 (by rfl) (by rfl))⟩,
  ⟨1574, .support (SupportBatch1.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok49 (by rfl) (by rfl))⟩,
  ⟨1575, .support (SupportBatch1.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok49 (by rfl) (by rfl))⟩,
  ⟨1576, .positive (stress1Chunk_sound StressBatch0.ok5 1576 (by decide))⟩]

theorem accepted : ∀ r ∈ Block16.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block16.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes16
