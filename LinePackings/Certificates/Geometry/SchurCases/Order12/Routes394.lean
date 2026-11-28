module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block394
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch77

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes394
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨22047, .support (SupportBatch77.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch77.ok21 (by rfl) (by rfl))⟩,
  ⟨22048, .support (SupportBatch77.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch77.ok21 (by rfl) (by rfl))⟩,
  ⟨22050, .support (SupportBatch77.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch77.ok21 (by rfl) (by rfl))⟩,
  ⟨22052, .support (SupportBatch77.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch77.ok21 (by rfl) (by rfl))⟩,
  ⟨22053, .support (SupportBatch77.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch77.ok22 (by rfl) (by rfl))⟩,
  ⟨22057, .support (SupportBatch77.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch77.ok22 (by rfl) (by rfl))⟩,
  ⟨22059, .support (SupportBatch77.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch77.ok22 (by rfl) (by rfl))⟩,
  ⟨22060, .support (SupportBatch77.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch77.ok22 (by rfl) (by rfl))⟩,
  ⟨22061, .support (SupportBatch77.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch77.ok23 (by rfl) (by rfl))⟩,
  ⟨22062, .support (SupportBatch77.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch77.ok23 (by rfl) (by rfl))⟩,
  ⟨22064, .support (SupportBatch77.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch77.ok23 (by rfl) (by rfl))⟩,
  ⟨22065, .support (SupportBatch77.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch77.ok23 (by rfl) (by rfl))⟩,
  ⟨22072, .support (SupportBatch77.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch77.ok24 (by rfl) (by rfl))⟩,
  ⟨22076, .support (SupportBatch77.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch77.ok24 (by rfl) (by rfl))⟩,
  ⟨22077, .support (SupportBatch77.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch77.ok24 (by rfl) (by rfl))⟩,
  ⟨22078, .support (SupportBatch77.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch77.ok24 (by rfl) (by rfl))⟩,
  ⟨22079, .support (SupportBatch77.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch77.ok25 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block394.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block394.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes394
