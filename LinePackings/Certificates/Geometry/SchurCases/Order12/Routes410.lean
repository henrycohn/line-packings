module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block410
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch80

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes410
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨23004, .support (SupportBatch80.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok19 (by rfl) (by rfl))⟩,
  ⟨23006, .support (SupportBatch80.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok19 (by rfl) (by rfl))⟩,
  ⟨23010, .support (SupportBatch80.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok19 (by rfl) (by rfl))⟩,
  ⟨23012, .support (SupportBatch80.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok19 (by rfl) (by rfl))⟩,
  ⟨23017, .support (SupportBatch80.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok20 (by rfl) (by rfl))⟩,
  ⟨23018, .support (SupportBatch80.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok20 (by rfl) (by rfl))⟩,
  ⟨23020, .support (SupportBatch80.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok20 (by rfl) (by rfl))⟩,
  ⟨23021, .support (SupportBatch80.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok20 (by rfl) (by rfl))⟩,
  ⟨23022, .support (SupportBatch80.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok21 (by rfl) (by rfl))⟩,
  ⟨23024, .support (SupportBatch80.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok21 (by rfl) (by rfl))⟩,
  ⟨23026, .support (SupportBatch80.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok21 (by rfl) (by rfl))⟩,
  ⟨23027, .support (SupportBatch80.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok21 (by rfl) (by rfl))⟩,
  ⟨23028, .support (SupportBatch80.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok22 (by rfl) (by rfl))⟩,
  ⟨23029, .support (SupportBatch80.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok22 (by rfl) (by rfl))⟩,
  ⟨23030, .support (SupportBatch80.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok22 (by rfl) (by rfl))⟩,
  ⟨23031, .support (SupportBatch80.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok22 (by rfl) (by rfl))⟩,
  ⟨23034, .support (SupportBatch80.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block410.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block410.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes410
