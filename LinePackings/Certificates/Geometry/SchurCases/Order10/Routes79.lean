module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block79
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch8

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes79
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨7887, .support (SupportBatch8.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok40 (by rfl) (by rfl))⟩,
  ⟨7892, .support (SupportBatch8.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok41 (by rfl) (by rfl))⟩,
  ⟨7893, .support (SupportBatch8.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok41 (by rfl) (by rfl))⟩,
  ⟨7938, .support (SupportBatch8.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok42 (by rfl) (by rfl))⟩,
  ⟨7946, .support (SupportBatch8.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok42 (by rfl) (by rfl))⟩,
  ⟨7951, .support (SupportBatch8.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok42 (by rfl) (by rfl))⟩,
  ⟨8003, .support (SupportBatch8.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok42 (by rfl) (by rfl))⟩,
  ⟨8027, .support (SupportBatch8.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok43 (by rfl) (by rfl))⟩,
  ⟨8038, .support (SupportBatch8.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok43 (by rfl) (by rfl))⟩,
  ⟨8220, .support (SupportBatch8.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok43 (by rfl) (by rfl))⟩,
  ⟨8325, .support (SupportBatch8.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok43 (by rfl) (by rfl))⟩,
  ⟨8334, .support (SupportBatch8.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok44 (by rfl) (by rfl))⟩,
  ⟨8382, .support (SupportBatch8.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok44 (by rfl) (by rfl))⟩,
  ⟨8390, .support (SupportBatch8.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok44 (by rfl) (by rfl))⟩,
  ⟨8411, .support (SupportBatch8.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok44 (by rfl) (by rfl))⟩,
  ⟨8442, .support (SupportBatch8.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok45 (by rfl) (by rfl))⟩,
  ⟨8485, .support (SupportBatch8.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok45 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block79.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block79.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes79
