module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block17
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch2

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes17
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨1577, .support (SupportBatch2.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok0 (by rfl) (by rfl))⟩,
  ⟨1578, .support (SupportBatch2.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok0 (by rfl) (by rfl))⟩,
  ⟨1580, .support (SupportBatch2.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok0 (by rfl) (by rfl))⟩,
  ⟨1581, .support (SupportBatch2.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok0 (by rfl) (by rfl))⟩,
  ⟨1582, .positive (stress1Chunk_sound StressBatch0.ok5 1582 (by decide))⟩,
  ⟨1583, .support (SupportBatch2.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok1 (by rfl) (by rfl))⟩,
  ⟨1584, .support (SupportBatch2.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok1 (by rfl) (by rfl))⟩,
  ⟨1586, .support (SupportBatch2.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok1 (by rfl) (by rfl))⟩,
  ⟨1587, .support (SupportBatch2.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok1 (by rfl) (by rfl))⟩,
  ⟨1604, .positive (stress1Chunk_sound StressBatch0.ok5 1604 (by decide))⟩,
  ⟨1605, .support (SupportBatch2.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok2 (by rfl) (by rfl))⟩,
  ⟨1608, .support (SupportBatch2.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok2 (by rfl) (by rfl))⟩,
  ⟨1609, .support (SupportBatch2.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok2 (by rfl) (by rfl))⟩,
  ⟨1610, .support (SupportBatch2.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok2 (by rfl) (by rfl))⟩,
  ⟨1611, .positive (stress1Chunk_sound StressBatch0.ok5 1611 (by decide))⟩,
  ⟨1612, .support (SupportBatch2.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok3 (by rfl) (by rfl))⟩,
  ⟨1613, .support (SupportBatch2.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok3 (by rfl) (by rfl))⟩,
  ⟨1615, .support (SupportBatch2.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok3 (by rfl) (by rfl))⟩,
  ⟨1616, .support (SupportBatch2.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok3 (by rfl) (by rfl))⟩,
  ⟨1621, .support (SupportBatch2.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok4 (by rfl) (by rfl))⟩,
  ⟨1623, .support (SupportBatch2.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok4 (by rfl) (by rfl))⟩,
  ⟨1624, .support (SupportBatch2.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok4 (by rfl) (by rfl))⟩,
  ⟨1627, .support (SupportBatch2.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok4 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block17.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block17.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes17
