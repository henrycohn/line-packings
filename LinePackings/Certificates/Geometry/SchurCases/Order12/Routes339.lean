module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block339
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch68

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes339
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19151, .support (SupportBatch68.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok19 (by rfl) (by rfl))⟩,
  ⟨19155, .support (SupportBatch68.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok20 (by rfl) (by rfl))⟩,
  ⟨19159, .support (SupportBatch68.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok20 (by rfl) (by rfl))⟩,
  ⟨19160, .support (SupportBatch68.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok20 (by rfl) (by rfl))⟩,
  ⟨19161, .support (SupportBatch68.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok20 (by rfl) (by rfl))⟩,
  ⟨19162, .support (SupportBatch68.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok21 (by rfl) (by rfl))⟩,
  ⟨19163, .support (SupportBatch68.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok21 (by rfl) (by rfl))⟩,
  ⟨19166, .support (SupportBatch68.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok21 (by rfl) (by rfl))⟩,
  ⟨19167, .support (SupportBatch68.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok21 (by rfl) (by rfl))⟩,
  ⟨19168, .support (SupportBatch68.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok22 (by rfl) (by rfl))⟩,
  ⟨19169, .support (SupportBatch68.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok22 (by rfl) (by rfl))⟩,
  ⟨19170, .support (SupportBatch68.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok22 (by rfl) (by rfl))⟩,
  ⟨19171, .support (SupportBatch68.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok22 (by rfl) (by rfl))⟩,
  ⟨19174, .support (SupportBatch68.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok23 (by rfl) (by rfl))⟩,
  ⟨19175, .support (SupportBatch68.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok23 (by rfl) (by rfl))⟩,
  ⟨19176, .support (SupportBatch68.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block339.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block339.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes339
