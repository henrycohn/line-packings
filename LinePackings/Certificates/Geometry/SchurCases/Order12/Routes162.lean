module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block162
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch36

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes162
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10053, .support (SupportBatch36.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok14 (by rfl) (by rfl))⟩,
  ⟨10055, .support (SupportBatch36.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok14 (by rfl) (by rfl))⟩,
  ⟨10056, .support (SupportBatch36.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok14 (by rfl) (by rfl))⟩,
  ⟨10057, .support (SupportBatch36.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok14 (by rfl) (by rfl))⟩,
  ⟨10058, .support (SupportBatch36.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok15 (by rfl) (by rfl))⟩,
  ⟨10059, .support (SupportBatch36.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok15 (by rfl) (by rfl))⟩,
  ⟨10060, .support (SupportBatch36.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok15 (by rfl) (by rfl))⟩,
  ⟨10061, .support (SupportBatch36.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok15 (by rfl) (by rfl))⟩,
  ⟨10062, .support (SupportBatch36.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok16 (by rfl) (by rfl))⟩,
  ⟨10063, .support (SupportBatch36.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok16 (by rfl) (by rfl))⟩,
  ⟨10064, .support (SupportBatch36.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok16 (by rfl) (by rfl))⟩,
  ⟨10065, .support (SupportBatch36.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok16 (by rfl) (by rfl))⟩,
  ⟨10066, .support (SupportBatch36.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok17 (by rfl) (by rfl))⟩,
  ⟨10068, .support (SupportBatch36.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok17 (by rfl) (by rfl))⟩,
  ⟨10070, .support (SupportBatch36.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok17 (by rfl) (by rfl))⟩,
  ⟨10071, .support (SupportBatch36.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok17 (by rfl) (by rfl))⟩,
  ⟨10072, .support (SupportBatch36.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok18 (by rfl) (by rfl))⟩,
  ⟨10073, .support (SupportBatch36.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok18 (by rfl) (by rfl))⟩,
  ⟨10074, .support (SupportBatch36.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok18 (by rfl) (by rfl))⟩,
  ⟨10075, .support (SupportBatch36.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok18 (by rfl) (by rfl))⟩,
  ⟨10076, .support (SupportBatch36.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok19 (by rfl) (by rfl))⟩,
  ⟨10077, .support (SupportBatch36.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok19 (by rfl) (by rfl))⟩,
  ⟨10079, .support (SupportBatch36.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok19 (by rfl) (by rfl))⟩,
  ⟨10080, .support (SupportBatch36.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok19 (by rfl) (by rfl))⟩,
  ⟨10081, .support (SupportBatch36.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok20 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block162.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block162.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes162
