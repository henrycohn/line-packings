module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block52
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch13

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes52
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨3866, .support (SupportBatch13.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok15 (by rfl) (by rfl))⟩,
  ⟨3868, .support (SupportBatch13.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok16 (by rfl) (by rfl))⟩,
  ⟨3869, .support (SupportBatch13.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok16 (by rfl) (by rfl))⟩,
  ⟨3870, .support (SupportBatch13.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok16 (by rfl) (by rfl))⟩,
  ⟨3871, .support (SupportBatch13.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok16 (by rfl) (by rfl))⟩,
  ⟨3872, .support (SupportBatch13.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok17 (by rfl) (by rfl))⟩,
  ⟨3873, .support (SupportBatch13.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok17 (by rfl) (by rfl))⟩,
  ⟨3874, .support (SupportBatch13.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok17 (by rfl) (by rfl))⟩,
  ⟨3875, .support (SupportBatch13.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok17 (by rfl) (by rfl))⟩,
  ⟨3876, .support (SupportBatch13.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok18 (by rfl) (by rfl))⟩,
  ⟨3878, .support (SupportBatch13.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok18 (by rfl) (by rfl))⟩,
  ⟨3879, .support (SupportBatch13.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok18 (by rfl) (by rfl))⟩,
  ⟨3880, .support (SupportBatch13.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok18 (by rfl) (by rfl))⟩,
  ⟨3881, .support (SupportBatch13.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok19 (by rfl) (by rfl))⟩,
  ⟨3882, .support (SupportBatch13.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok19 (by rfl) (by rfl))⟩,
  ⟨3883, .support (SupportBatch13.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok19 (by rfl) (by rfl))⟩,
  ⟨3884, .support (SupportBatch13.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok19 (by rfl) (by rfl))⟩,
  ⟨3885, .support (SupportBatch13.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok20 (by rfl) (by rfl))⟩,
  ⟨3886, .support (SupportBatch13.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok20 (by rfl) (by rfl))⟩,
  ⟨3888, .support (SupportBatch13.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok20 (by rfl) (by rfl))⟩,
  ⟨3889, .support (SupportBatch13.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok20 (by rfl) (by rfl))⟩,
  ⟨3891, .support (SupportBatch13.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok21 (by rfl) (by rfl))⟩,
  ⟨3892, .support (SupportBatch13.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok21 (by rfl) (by rfl))⟩,
  ⟨3893, .support (SupportBatch13.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok21 (by rfl) (by rfl))⟩,
  ⟨3894, .support (SupportBatch13.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok21 (by rfl) (by rfl))⟩,
  ⟨3895, .support (SupportBatch13.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok22 (by rfl) (by rfl))⟩,
  ⟨3897, .support (SupportBatch13.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok22 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block52.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block52.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes52
