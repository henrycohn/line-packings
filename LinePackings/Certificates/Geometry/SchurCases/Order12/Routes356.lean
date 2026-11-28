module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block356
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch71

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes356
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19780, .support (SupportBatch71.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok16 (by rfl) (by rfl))⟩,
  ⟨19782, .support (SupportBatch71.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok16 (by rfl) (by rfl))⟩,
  ⟨19783, .support (SupportBatch71.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok16 (by rfl) (by rfl))⟩,
  ⟨19784, .support (SupportBatch71.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok17 (by rfl) (by rfl))⟩,
  ⟨19785, .support (SupportBatch71.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok17 (by rfl) (by rfl))⟩,
  ⟨19794, .support (SupportBatch71.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok19 (by rfl) (by rfl))⟩,
  ⟨19795, .support (SupportBatch71.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok19 (by rfl) (by rfl))⟩,
  ⟨19796, .support (SupportBatch71.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok20 (by rfl) (by rfl))⟩,
  ⟨19797, .support (SupportBatch71.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok20 (by rfl) (by rfl))⟩,
  ⟨19800, .support (SupportBatch71.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok20 (by rfl) (by rfl))⟩,
  ⟨19804, .support (SupportBatch71.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok20 (by rfl) (by rfl))⟩,
  ⟨19805, .support (SupportBatch71.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok21 (by rfl) (by rfl))⟩,
  ⟨19807, .support (SupportBatch71.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok21 (by rfl) (by rfl))⟩,
  ⟨19808, .support (SupportBatch71.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok21 (by rfl) (by rfl))⟩,
  ⟨19809, .support (SupportBatch71.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok21 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block356.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block356.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes356
