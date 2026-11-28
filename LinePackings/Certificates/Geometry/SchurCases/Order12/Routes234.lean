module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block234
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch49

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes234
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨13251, .support (SupportBatch49.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok18 (by rfl) (by rfl))⟩,
  ⟨13252, .support (SupportBatch49.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok18 (by rfl) (by rfl))⟩,
  ⟨13253, .support (SupportBatch49.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok18 (by rfl) (by rfl))⟩,
  ⟨13254, .support (SupportBatch49.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok18 (by rfl) (by rfl))⟩,
  ⟨13259, .support (SupportBatch49.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok20 (by rfl) (by rfl))⟩,
  ⟨13260, .support (SupportBatch49.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok20 (by rfl) (by rfl))⟩,
  ⟨13261, .support (SupportBatch49.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok20 (by rfl) (by rfl))⟩,
  ⟨13262, .support (SupportBatch49.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok20 (by rfl) (by rfl))⟩,
  ⟨13264, .support (SupportBatch49.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok21 (by rfl) (by rfl))⟩,
  ⟨13266, .support (SupportBatch49.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok21 (by rfl) (by rfl))⟩,
  ⟨13267, .support (SupportBatch49.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok21 (by rfl) (by rfl))⟩,
  ⟨13270, .support (SupportBatch49.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok21 (by rfl) (by rfl))⟩,
  ⟨13274, .support (SupportBatch49.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok22 (by rfl) (by rfl))⟩,
  ⟨13279, .support (SupportBatch49.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok22 (by rfl) (by rfl))⟩,
  ⟨13280, .support (SupportBatch49.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok23 (by rfl) (by rfl))⟩,
  ⟨13282, .support (SupportBatch49.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok23 (by rfl) (by rfl))⟩,
  ⟨13286, .support (SupportBatch49.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok24 (by rfl) (by rfl))⟩,
  ⟨13287, .support (SupportBatch49.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok24 (by rfl) (by rfl))⟩,
  ⟨13289, .support (SupportBatch49.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok24 (by rfl) (by rfl))⟩,
  ⟨13291, .support (SupportBatch49.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok25 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block234.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block234.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes234
