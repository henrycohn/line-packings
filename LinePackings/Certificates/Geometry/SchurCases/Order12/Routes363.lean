module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block363
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch72

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes363
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨20054, .support (SupportBatch72.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok21 (by rfl) (by rfl))⟩,
  ⟨20057, .support (SupportBatch72.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok21 (by rfl) (by rfl))⟩,
  ⟨20061, .support (SupportBatch72.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok21 (by rfl) (by rfl))⟩,
  ⟨20063, .support (SupportBatch72.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok21 (by rfl) (by rfl))⟩,
  ⟨20064, .support (SupportBatch72.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok22 (by rfl) (by rfl))⟩,
  ⟨20065, .support (SupportBatch72.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok22 (by rfl) (by rfl))⟩,
  ⟨20067, .support (SupportBatch72.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok22 (by rfl) (by rfl))⟩,
  ⟨20068, .support (SupportBatch72.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok22 (by rfl) (by rfl))⟩,
  ⟨20069, .support (SupportBatch72.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok23 (by rfl) (by rfl))⟩,
  ⟨20070, .support (SupportBatch72.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok23 (by rfl) (by rfl))⟩,
  ⟨20073, .support (SupportBatch72.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok23 (by rfl) (by rfl))⟩,
  ⟨20075, .support (SupportBatch72.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok23 (by rfl) (by rfl))⟩,
  ⟨20076, .support (SupportBatch72.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok24 (by rfl) (by rfl))⟩,
  ⟨20082, .support (SupportBatch72.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok24 (by rfl) (by rfl))⟩,
  ⟨20083, .support (SupportBatch72.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok24 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block363.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block363.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes363
