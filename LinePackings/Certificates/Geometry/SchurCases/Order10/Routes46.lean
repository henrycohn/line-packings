module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block46
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch5

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes46
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨3862, .support (SupportBatch5.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok22 (by rfl) (by rfl))⟩,
  ⟨3869, .support (SupportBatch5.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok22 (by rfl) (by rfl))⟩,
  ⟨3870, .support (SupportBatch5.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok22 (by rfl) (by rfl))⟩,
  ⟨3872, .support (SupportBatch5.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok22 (by rfl) (by rfl))⟩,
  ⟨3876, .positive (stress1Chunk_sound StressBatch0.ok10 3876 (by decide))⟩,
  ⟨3877, .support (SupportBatch5.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok23 (by rfl) (by rfl))⟩,
  ⟨3880, .support (SupportBatch5.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok23 (by rfl) (by rfl))⟩,
  ⟨3881, .support (SupportBatch5.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok23 (by rfl) (by rfl))⟩,
  ⟨3885, .support (SupportBatch5.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok23 (by rfl) (by rfl))⟩,
  ⟨3887, .support (SupportBatch5.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok24 (by rfl) (by rfl))⟩,
  ⟨3888, .positive (stress1Chunk_sound StressBatch0.ok10 3888 (by decide))⟩,
  ⟨3889, .support (SupportBatch5.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok24 (by rfl) (by rfl))⟩,
  ⟨3890, .support (SupportBatch5.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok24 (by rfl) (by rfl))⟩,
  ⟨3894, .support (SupportBatch5.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok24 (by rfl) (by rfl))⟩,
  ⟨3896, .support (SupportBatch5.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok25 (by rfl) (by rfl))⟩,
  ⟨3897, .positive (stress1Chunk_sound StressBatch0.ok10 3897 (by decide))⟩,
  ⟨3898, .support (SupportBatch5.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok25 (by rfl) (by rfl))⟩,
  ⟨3899, .support (SupportBatch5.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok25 (by rfl) (by rfl))⟩,
  ⟨3900, .support (SupportBatch5.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok25 (by rfl) (by rfl))⟩,
  ⟨3901, .support (SupportBatch5.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok26 (by rfl) (by rfl))⟩,
  ⟨3904, .support (SupportBatch5.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok26 (by rfl) (by rfl))⟩,
  ⟨3905, .support (SupportBatch5.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok26 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block46.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block46.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes46
