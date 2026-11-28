module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block362
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch72

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes362
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨20025, .support (SupportBatch72.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok16 (by rfl) (by rfl))⟩,
  ⟨20027, .support (SupportBatch72.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok16 (by rfl) (by rfl))⟩,
  ⟨20029, .support (SupportBatch72.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok16 (by rfl) (by rfl))⟩,
  ⟨20030, .support (SupportBatch72.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok16 (by rfl) (by rfl))⟩,
  ⟨20032, .support (SupportBatch72.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok17 (by rfl) (by rfl))⟩,
  ⟨20033, .support (SupportBatch72.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok17 (by rfl) (by rfl))⟩,
  ⟨20034, .support (SupportBatch72.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok17 (by rfl) (by rfl))⟩,
  ⟨20035, .support (SupportBatch72.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok17 (by rfl) (by rfl))⟩,
  ⟨20036, .support (SupportBatch72.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok18 (by rfl) (by rfl))⟩,
  ⟨20037, .support (SupportBatch72.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok18 (by rfl) (by rfl))⟩,
  ⟨20038, .support (SupportBatch72.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok18 (by rfl) (by rfl))⟩,
  ⟨20039, .support (SupportBatch72.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok18 (by rfl) (by rfl))⟩,
  ⟨20040, .support (SupportBatch72.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok19 (by rfl) (by rfl))⟩,
  ⟨20044, .support (SupportBatch72.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok19 (by rfl) (by rfl))⟩,
  ⟨20046, .support (SupportBatch72.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok19 (by rfl) (by rfl))⟩,
  ⟨20047, .support (SupportBatch72.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok19 (by rfl) (by rfl))⟩,
  ⟨20048, .support (SupportBatch72.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok20 (by rfl) (by rfl))⟩,
  ⟨20049, .support (SupportBatch72.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok20 (by rfl) (by rfl))⟩,
  ⟨20052, .support (SupportBatch72.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok20 (by rfl) (by rfl))⟩,
  ⟨20053, .support (SupportBatch72.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok20 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block362.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block362.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes362
