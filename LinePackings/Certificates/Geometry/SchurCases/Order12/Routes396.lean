module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block396
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch78

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes396
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨22107, .support (SupportBatch78.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok2 (by rfl) (by rfl))⟩,
  ⟨22109, .support (SupportBatch78.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok2 (by rfl) (by rfl))⟩,
  ⟨22110, .support (SupportBatch78.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok2 (by rfl) (by rfl))⟩,
  ⟨22112, .support (SupportBatch78.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok2 (by rfl) (by rfl))⟩,
  ⟨22118, .support (SupportBatch78.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok3 (by rfl) (by rfl))⟩,
  ⟨22119, .support (SupportBatch78.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok3 (by rfl) (by rfl))⟩,
  ⟨22120, .support (SupportBatch78.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok3 (by rfl) (by rfl))⟩,
  ⟨22122, .support (SupportBatch78.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok3 (by rfl) (by rfl))⟩,
  ⟨22126, .support (SupportBatch78.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok4 (by rfl) (by rfl))⟩,
  ⟨22127, .support (SupportBatch78.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok4 (by rfl) (by rfl))⟩,
  ⟨22129, .support (SupportBatch78.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok4 (by rfl) (by rfl))⟩,
  ⟨22130, .support (SupportBatch78.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok4 (by rfl) (by rfl))⟩,
  ⟨22133, .support (SupportBatch78.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block396.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block396.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes396
