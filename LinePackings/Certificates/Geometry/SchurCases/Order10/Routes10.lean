module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block10
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch1

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes10
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨622, .support (SupportBatch1.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok7 (by rfl) (by rfl))⟩,
  ⟨623, .support (SupportBatch1.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok7 (by rfl) (by rfl))⟩,
  ⟨624, .support (SupportBatch1.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok7 (by rfl) (by rfl))⟩,
  ⟨625, .support (SupportBatch1.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok8 (by rfl) (by rfl))⟩,
  ⟨626, .positive (stress1Chunk_sound StressBatch0.ok4 626 (by decide))⟩,
  ⟨628, .positive (stress1Chunk_sound StressBatch0.ok4 628 (by decide))⟩,
  ⟨629, .positive (stress1Chunk_sound StressBatch0.ok4 629 (by decide))⟩,
  ⟨630, .support (SupportBatch1.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok8 (by rfl) (by rfl))⟩,
  ⟨633, .support (SupportBatch1.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok9 (by rfl) (by rfl))⟩,
  ⟨636, .support (SupportBatch1.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok9 (by rfl) (by rfl))⟩,
  ⟨637, .positive (stress1Chunk_sound StressBatch0.ok4 637 (by decide))⟩,
  ⟨638, .support (SupportBatch1.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok9 (by rfl) (by rfl))⟩,
  ⟨639, .support (SupportBatch1.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok10 (by rfl) (by rfl))⟩,
  ⟨640, .support (SupportBatch1.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok10 (by rfl) (by rfl))⟩,
  ⟨644, .support (SupportBatch1.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok10 (by rfl) (by rfl))⟩,
  ⟨645, .positive (stress1Chunk_sound StressBatch0.ok4 645 (by decide))⟩,
  ⟨646, .support (SupportBatch1.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok10 (by rfl) (by rfl))⟩,
  ⟨647, .support (SupportBatch1.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok11 (by rfl) (by rfl))⟩,
  ⟨648, .support (SupportBatch1.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok11 (by rfl) (by rfl))⟩,
  ⟨649, .support (SupportBatch1.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok11 (by rfl) (by rfl))⟩,
  ⟨650, .support (SupportBatch1.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok11 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block10.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block10.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes10
