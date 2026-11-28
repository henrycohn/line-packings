module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block18
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch2

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes18
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨1628, .support (SupportBatch2.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok5 (by rfl) (by rfl))⟩,
  ⟨1629, .positive (stress1Chunk_sound StressBatch0.ok6 1629 (by decide))⟩,
  ⟨1639, .support (SupportBatch2.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok5 (by rfl) (by rfl))⟩,
  ⟨1640, .support (SupportBatch2.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok5 (by rfl) (by rfl))⟩,
  ⟨1641, .support (SupportBatch2.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok5 (by rfl) (by rfl))⟩,
  ⟨1642, .support (SupportBatch2.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok6 (by rfl) (by rfl))⟩,
  ⟨1643, .support (SupportBatch2.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok6 (by rfl) (by rfl))⟩,
  ⟨1644, .positive (stress1Chunk_sound StressBatch0.ok6 1644 (by decide))⟩,
  ⟨1652, .support (SupportBatch2.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok6 (by rfl) (by rfl))⟩,
  ⟨1654, .support (SupportBatch2.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok6 (by rfl) (by rfl))⟩,
  ⟨1661, .support (SupportBatch2.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok7 (by rfl) (by rfl))⟩,
  ⟨1663, .support (SupportBatch2.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok7 (by rfl) (by rfl))⟩,
  ⟨1670, .support (SupportBatch2.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok7 (by rfl) (by rfl))⟩,
  ⟨1672, .support (SupportBatch2.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok8 (by rfl) (by rfl))⟩,
  ⟨1686, .support (SupportBatch2.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok8 (by rfl) (by rfl))⟩,
  ⟨1687, .support (SupportBatch2.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok8 (by rfl) (by rfl))⟩,
  ⟨1689, .support (SupportBatch2.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok8 (by rfl) (by rfl))⟩,
  ⟨1690, .support (SupportBatch2.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok9 (by rfl) (by rfl))⟩,
  ⟨1697, .support (SupportBatch2.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok9 (by rfl) (by rfl))⟩,
  ⟨1698, .support (SupportBatch2.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok9 (by rfl) (by rfl))⟩,
  ⟨1699, .support (SupportBatch2.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok9 (by rfl) (by rfl))⟩,
  ⟨1701, .support (SupportBatch2.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok10 (by rfl) (by rfl))⟩,
  ⟨1704, .support (SupportBatch2.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok10 (by rfl) (by rfl))⟩,
  ⟨1714, .support (SupportBatch2.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok10 (by rfl) (by rfl))⟩,
  ⟨1718, .support (SupportBatch2.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok10 (by rfl) (by rfl))⟩,
  ⟨1720, .support (SupportBatch2.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok11 (by rfl) (by rfl))⟩,
  ⟨1722, .support (SupportBatch2.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok11 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block18.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block18.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes18
