module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block58
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch14

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes58
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨4091, .support (SupportBatch14.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok18 (by rfl) (by rfl))⟩,
  ⟨4092, .support (SupportBatch14.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok18 (by rfl) (by rfl))⟩,
  ⟨4093, .support (SupportBatch14.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok18 (by rfl) (by rfl))⟩,
  ⟨4094, .support (SupportBatch14.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok19 (by rfl) (by rfl))⟩,
  ⟨4095, .support (SupportBatch14.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok19 (by rfl) (by rfl))⟩,
  ⟨4096, .support (SupportBatch14.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok19 (by rfl) (by rfl))⟩,
  ⟨4097, .support (SupportBatch14.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok19 (by rfl) (by rfl))⟩,
  ⟨4098, .support (SupportBatch14.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok20 (by rfl) (by rfl))⟩,
  ⟨4100, .support (SupportBatch14.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok20 (by rfl) (by rfl))⟩,
  ⟨4101, .support (SupportBatch14.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok20 (by rfl) (by rfl))⟩,
  ⟨4102, .support (SupportBatch14.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok20 (by rfl) (by rfl))⟩,
  ⟨4103, .support (SupportBatch14.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok21 (by rfl) (by rfl))⟩,
  ⟨4106, .support (SupportBatch14.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok21 (by rfl) (by rfl))⟩,
  ⟨4108, .support (SupportBatch14.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok21 (by rfl) (by rfl))⟩,
  ⟨4113, .support (SupportBatch14.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok22 (by rfl) (by rfl))⟩,
  ⟨4115, .support (SupportBatch14.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok22 (by rfl) (by rfl))⟩,
  ⟨4117, .support (SupportBatch14.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok22 (by rfl) (by rfl))⟩,
  ⟨4118, .support (SupportBatch14.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok23 (by rfl) (by rfl))⟩,
  ⟨4119, .support (SupportBatch14.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok23 (by rfl) (by rfl))⟩,
  ⟨4120, .support (SupportBatch14.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok23 (by rfl) (by rfl))⟩,
  ⟨4121, .support (SupportBatch14.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok23 (by rfl) (by rfl))⟩,
  ⟨4123, .support (SupportBatch14.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok24 (by rfl) (by rfl))⟩,
  ⟨4124, .support (SupportBatch14.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok24 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block58.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block58.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes58
