module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block53
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch6

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes53
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨4164, .support (SupportBatch6.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok7 (by rfl) (by rfl))⟩,
  ⟨4168, .support (SupportBatch6.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok7 (by rfl) (by rfl))⟩,
  ⟨4170, .support (SupportBatch6.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok8 (by rfl) (by rfl))⟩,
  ⟨4174, .support (SupportBatch6.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok8 (by rfl) (by rfl))⟩,
  ⟨4176, .support (SupportBatch6.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok8 (by rfl) (by rfl))⟩,
  ⟨4183, .support (SupportBatch6.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok8 (by rfl) (by rfl))⟩,
  ⟨4187, .support (SupportBatch6.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok9 (by rfl) (by rfl))⟩,
  ⟨4188, .support (SupportBatch6.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok9 (by rfl) (by rfl))⟩,
  ⟨4190, .support (SupportBatch6.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok9 (by rfl) (by rfl))⟩,
  ⟨4191, .support (SupportBatch6.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok9 (by rfl) (by rfl))⟩,
  ⟨4193, .support (SupportBatch6.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok10 (by rfl) (by rfl))⟩,
  ⟨4194, .positive (stress1Chunk_sound StressBatch0.ok11 4194 (by decide))⟩,
  ⟨4195, .support (SupportBatch6.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok10 (by rfl) (by rfl))⟩,
  ⟨4196, .support (SupportBatch6.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok10 (by rfl) (by rfl))⟩,
  ⟨4200, .support (SupportBatch6.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok11 (by rfl) (by rfl))⟩,
  ⟨4204, .support (SupportBatch6.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok11 (by rfl) (by rfl))⟩,
  ⟨4212, .support (SupportBatch6.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok11 (by rfl) (by rfl))⟩,
  ⟨4216, .support (SupportBatch6.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok11 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block53.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block53.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes53
