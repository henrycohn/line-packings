module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block75
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch8

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes75
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨7157, .support (SupportBatch8.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok17 (by rfl) (by rfl))⟩,
  ⟨7171, .support (SupportBatch8.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok17 (by rfl) (by rfl))⟩,
  ⟨7182, .support (SupportBatch8.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok18 (by rfl) (by rfl))⟩,
  ⟨7201, .support (SupportBatch8.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok18 (by rfl) (by rfl))⟩,
  ⟨7211, .support (SupportBatch8.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok18 (by rfl) (by rfl))⟩,
  ⟨7227, .support (SupportBatch8.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok18 (by rfl) (by rfl))⟩,
  ⟨7230, .support (SupportBatch8.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok19 (by rfl) (by rfl))⟩,
  ⟨7235, .support (SupportBatch8.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok19 (by rfl) (by rfl))⟩,
  ⟨7236, .support (SupportBatch8.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok19 (by rfl) (by rfl))⟩,
  ⟨7237, .support (SupportBatch8.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok20 (by rfl) (by rfl))⟩,
  ⟨7238, .support (SupportBatch8.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok20 (by rfl) (by rfl))⟩,
  ⟨7239, .support (SupportBatch8.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok20 (by rfl) (by rfl))⟩,
  ⟨7249, .support (SupportBatch8.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok20 (by rfl) (by rfl))⟩,
  ⟨7250, .support (SupportBatch8.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok21 (by rfl) (by rfl))⟩,
  ⟨7258, .support (SupportBatch8.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok21 (by rfl) (by rfl))⟩,
  ⟨7260, .support (SupportBatch8.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok21 (by rfl) (by rfl))⟩,
  ⟨7272, .support (SupportBatch8.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok22 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block75.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block75.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes75
