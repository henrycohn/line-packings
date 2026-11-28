module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block50
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch5

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes50
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨4021, .support (SupportBatch5.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok40 (by rfl) (by rfl))⟩,
  ⟨4028, .positive (stress1Chunk_sound StressBatch0.ok11 4028 (by decide))⟩,
  ⟨4029, .support (SupportBatch5.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok41 (by rfl) (by rfl))⟩,
  ⟨4032, .support (SupportBatch5.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok42 (by rfl) (by rfl))⟩,
  ⟨4041, .support (SupportBatch5.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok42 (by rfl) (by rfl))⟩,
  ⟨4043, .support (SupportBatch5.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok42 (by rfl) (by rfl))⟩,
  ⟨4044, .positive (stress1Chunk_sound StressBatch0.ok11 4044 (by decide))⟩,
  ⟨4045, .support (SupportBatch5.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok43 (by rfl) (by rfl))⟩,
  ⟨4046, .support (SupportBatch5.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok43 (by rfl) (by rfl))⟩,
  ⟨4047, .support (SupportBatch5.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok43 (by rfl) (by rfl))⟩,
  ⟨4048, .support (SupportBatch5.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok43 (by rfl) (by rfl))⟩,
  ⟨4050, .support (SupportBatch5.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok44 (by rfl) (by rfl))⟩,
  ⟨4053, .positive (stress1Chunk_sound StressBatch0.ok11 4053 (by decide))⟩,
  ⟨4054, .support (SupportBatch5.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok44 (by rfl) (by rfl))⟩,
  ⟨4056, .support (SupportBatch5.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok44 (by rfl) (by rfl))⟩,
  ⟨4057, .support (SupportBatch5.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok44 (by rfl) (by rfl))⟩,
  ⟨4058, .positive (stress1Chunk_sound StressBatch0.ok11 4058 (by decide))⟩,
  ⟨4059, .support (SupportBatch5.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok45 (by rfl) (by rfl))⟩,
  ⟨4060, .support (SupportBatch5.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok45 (by rfl) (by rfl))⟩,
  ⟨4062, .support (SupportBatch5.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok45 (by rfl) (by rfl))⟩,
  ⟨4063, .support (SupportBatch5.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok45 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block50.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block50.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes50
