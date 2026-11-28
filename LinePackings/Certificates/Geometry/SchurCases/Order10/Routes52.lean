module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block52
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch6

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes52
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨4129, .support (SupportBatch6.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok2 (by rfl) (by rfl))⟩,
  ⟨4131, .support (SupportBatch6.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok2 (by rfl) (by rfl))⟩,
  ⟨4135, .support (SupportBatch6.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok3 (by rfl) (by rfl))⟩,
  ⟨4140, .support (SupportBatch6.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok3 (by rfl) (by rfl))⟩,
  ⟨4142, .positive (stress1Chunk_sound StressBatch0.ok11 4142 (by decide))⟩,
  ⟨4143, .support (SupportBatch6.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok4 (by rfl) (by rfl))⟩,
  ⟨4144, .support (SupportBatch6.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok4 (by rfl) (by rfl))⟩,
  ⟨4145, .support (SupportBatch6.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok4 (by rfl) (by rfl))⟩,
  ⟨4146, .positive (stress1Chunk_sound StressBatch0.ok11 4146 (by decide))⟩,
  ⟨4148, .support (SupportBatch6.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok5 (by rfl) (by rfl))⟩,
  ⟨4149, .support (SupportBatch6.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok5 (by rfl) (by rfl))⟩,
  ⟨4150, .support (SupportBatch6.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok5 (by rfl) (by rfl))⟩,
  ⟨4152, .support (SupportBatch6.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok6 (by rfl) (by rfl))⟩,
  ⟨4154, .support (SupportBatch6.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok6 (by rfl) (by rfl))⟩,
  ⟨4158, .support (SupportBatch6.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok6 (by rfl) (by rfl))⟩,
  ⟨4160, .support (SupportBatch6.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok6 (by rfl) (by rfl))⟩,
  ⟨4161, .support (SupportBatch6.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok7 (by rfl) (by rfl))⟩,
  ⟨4162, .support (SupportBatch6.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block52.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block52.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes52
