module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block443
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch87

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes443
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨26746, .support (SupportBatch87.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok19 (by rfl) (by rfl))⟩,
  ⟨26748, .support (SupportBatch87.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok19 (by rfl) (by rfl))⟩,
  ⟨26749, .support (SupportBatch87.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok20 (by rfl) (by rfl))⟩,
  ⟨26750, .support (SupportBatch87.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok20 (by rfl) (by rfl))⟩,
  ⟨26753, .support (SupportBatch87.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok20 (by rfl) (by rfl))⟩,
  ⟨26758, .support (SupportBatch87.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok21 (by rfl) (by rfl))⟩,
  ⟨26759, .support (SupportBatch87.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok21 (by rfl) (by rfl))⟩,
  ⟨26760, .support (SupportBatch87.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok21 (by rfl) (by rfl))⟩,
  ⟨26762, .support (SupportBatch87.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok21 (by rfl) (by rfl))⟩,
  ⟨26763, .support (SupportBatch87.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok22 (by rfl) (by rfl))⟩,
  ⟨26764, .support (SupportBatch87.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok22 (by rfl) (by rfl))⟩,
  ⟨26765, .support (SupportBatch87.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok22 (by rfl) (by rfl))⟩,
  ⟨26766, .support (SupportBatch87.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok22 (by rfl) (by rfl))⟩,
  ⟨26767, .support (SupportBatch87.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok23 (by rfl) (by rfl))⟩,
  ⟨26770, .support (SupportBatch87.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok23 (by rfl) (by rfl))⟩,
  ⟨26771, .support (SupportBatch87.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok23 (by rfl) (by rfl))⟩,
  ⟨26772, .support (SupportBatch87.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok23 (by rfl) (by rfl))⟩,
  ⟨26773, .support (SupportBatch87.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok24 (by rfl) (by rfl))⟩,
  ⟨26774, .support (SupportBatch87.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok24 (by rfl) (by rfl))⟩,
  ⟨26783, .support (SupportBatch87.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok24 (by rfl) (by rfl))⟩,
  ⟨26784, .support (SupportBatch87.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok24 (by rfl) (by rfl))⟩,
  ⟨26785, .support (SupportBatch87.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok25 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block443.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block443.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes443
