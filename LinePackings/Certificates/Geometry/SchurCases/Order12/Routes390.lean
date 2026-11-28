module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block390
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch76

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes390
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨21777, .support (SupportBatch76.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok20 (by rfl) (by rfl))⟩,
  ⟨21778, .support (SupportBatch76.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok20 (by rfl) (by rfl))⟩,
  ⟨21779, .support (SupportBatch76.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok20 (by rfl) (by rfl))⟩,
  ⟨21781, .support (SupportBatch76.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok20 (by rfl) (by rfl))⟩,
  ⟨21782, .support (SupportBatch76.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok21 (by rfl) (by rfl))⟩,
  ⟨21783, .support (SupportBatch76.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok21 (by rfl) (by rfl))⟩,
  ⟨21785, .support (SupportBatch76.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok21 (by rfl) (by rfl))⟩,
  ⟨21786, .support (SupportBatch76.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok22 (by rfl) (by rfl))⟩,
  ⟨21788, .support (SupportBatch76.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok22 (by rfl) (by rfl))⟩,
  ⟨21790, .support (SupportBatch76.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok22 (by rfl) (by rfl))⟩,
  ⟨21791, .support (SupportBatch76.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok22 (by rfl) (by rfl))⟩,
  ⟨21792, .support (SupportBatch76.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok23 (by rfl) (by rfl))⟩,
  ⟨21793, .support (SupportBatch76.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok23 (by rfl) (by rfl))⟩,
  ⟨21794, .support (SupportBatch76.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok23 (by rfl) (by rfl))⟩,
  ⟨21806, .support (SupportBatch76.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok24 (by rfl) (by rfl))⟩,
  ⟨21807, .support (SupportBatch76.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok24 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block390.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block390.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes390
