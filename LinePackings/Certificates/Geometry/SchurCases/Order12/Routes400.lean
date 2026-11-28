module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block400
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch78

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes400
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨22297, .support (SupportBatch78.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok17 (by rfl) (by rfl))⟩,
  ⟨22299, .support (SupportBatch78.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok18 (by rfl) (by rfl))⟩,
  ⟨22301, .support (SupportBatch78.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok18 (by rfl) (by rfl))⟩,
  ⟨22303, .support (SupportBatch78.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok18 (by rfl) (by rfl))⟩,
  ⟨22304, .support (SupportBatch78.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok18 (by rfl) (by rfl))⟩,
  ⟨22305, .support (SupportBatch78.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok19 (by rfl) (by rfl))⟩,
  ⟨22306, .support (SupportBatch78.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok19 (by rfl) (by rfl))⟩,
  ⟨22315, .support (SupportBatch78.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok19 (by rfl) (by rfl))⟩,
  ⟨22318, .support (SupportBatch78.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok19 (by rfl) (by rfl))⟩,
  ⟨22326, .support (SupportBatch78.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok20 (by rfl) (by rfl))⟩,
  ⟨22328, .support (SupportBatch78.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok20 (by rfl) (by rfl))⟩,
  ⟨22350, .support (SupportBatch78.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok20 (by rfl) (by rfl))⟩,
  ⟨22355, .support (SupportBatch78.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok20 (by rfl) (by rfl))⟩,
  ⟨22366, .support (SupportBatch78.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok21 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block400.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block400.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes400
