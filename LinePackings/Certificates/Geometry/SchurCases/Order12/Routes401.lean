module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block401
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch78

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes401
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨22378, .support (SupportBatch78.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok21 (by rfl) (by rfl))⟩,
  ⟨22381, .support (SupportBatch78.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok21 (by rfl) (by rfl))⟩,
  ⟨22385, .support (SupportBatch78.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok21 (by rfl) (by rfl))⟩,
  ⟨22387, .support (SupportBatch78.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok22 (by rfl) (by rfl))⟩,
  ⟨22389, .support (SupportBatch78.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok22 (by rfl) (by rfl))⟩,
  ⟨22391, .support (SupportBatch78.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok22 (by rfl) (by rfl))⟩,
  ⟨22401, .support (SupportBatch78.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok22 (by rfl) (by rfl))⟩,
  ⟨22402, .support (SupportBatch78.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok23 (by rfl) (by rfl))⟩,
  ⟨22403, .support (SupportBatch78.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok23 (by rfl) (by rfl))⟩,
  ⟨22405, .support (SupportBatch78.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok23 (by rfl) (by rfl))⟩,
  ⟨22407, .support (SupportBatch78.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok23 (by rfl) (by rfl))⟩,
  ⟨22408, .support (SupportBatch78.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok24 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block401.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block401.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes401
