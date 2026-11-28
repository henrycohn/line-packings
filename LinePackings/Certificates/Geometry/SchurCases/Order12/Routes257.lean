module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block257
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch54

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes257
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15047, .support (SupportBatch54.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok19 (by rfl) (by rfl))⟩,
  ⟨15052, .support (SupportBatch54.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok19 (by rfl) (by rfl))⟩,
  ⟨15053, .support (SupportBatch54.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok19 (by rfl) (by rfl))⟩,
  ⟨15054, .support (SupportBatch54.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok19 (by rfl) (by rfl))⟩,
  ⟨15055, .support (SupportBatch54.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok20 (by rfl) (by rfl))⟩,
  ⟨15058, .support (SupportBatch54.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok20 (by rfl) (by rfl))⟩,
  ⟨15059, .support (SupportBatch54.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok20 (by rfl) (by rfl))⟩,
  ⟨15060, .support (SupportBatch54.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok20 (by rfl) (by rfl))⟩,
  ⟨15061, .support (SupportBatch54.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok21 (by rfl) (by rfl))⟩,
  ⟨15062, .support (SupportBatch54.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok21 (by rfl) (by rfl))⟩,
  ⟨15064, .support (SupportBatch54.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok21 (by rfl) (by rfl))⟩,
  ⟨15065, .support (SupportBatch54.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok21 (by rfl) (by rfl))⟩,
  ⟨15066, .support (SupportBatch54.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok22 (by rfl) (by rfl))⟩,
  ⟨15067, .support (SupportBatch54.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok22 (by rfl) (by rfl))⟩,
  ⟨15068, .support (SupportBatch54.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok22 (by rfl) (by rfl))⟩,
  ⟨15071, .support (SupportBatch54.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok22 (by rfl) (by rfl))⟩,
  ⟨15072, .support (SupportBatch54.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok23 (by rfl) (by rfl))⟩,
  ⟨15073, .support (SupportBatch54.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok23 (by rfl) (by rfl))⟩,
  ⟨15075, .support (SupportBatch54.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok23 (by rfl) (by rfl))⟩,
  ⟨15076, .support (SupportBatch54.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok23 (by rfl) (by rfl))⟩,
  ⟨15078, .support (SupportBatch54.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok24 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block257.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block257.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes257
