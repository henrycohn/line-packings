module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block397
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch78

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes397
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨22139, .support (SupportBatch78.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok5 (by rfl) (by rfl))⟩,
  ⟨22148, .support (SupportBatch78.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok5 (by rfl) (by rfl))⟩,
  ⟨22160, .support (SupportBatch78.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok5 (by rfl) (by rfl))⟩,
  ⟨22161, .support (SupportBatch78.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok6 (by rfl) (by rfl))⟩,
  ⟨22162, .support (SupportBatch78.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok6 (by rfl) (by rfl))⟩,
  ⟨22164, .support (SupportBatch78.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok6 (by rfl) (by rfl))⟩,
  ⟨22169, .support (SupportBatch78.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok6 (by rfl) (by rfl))⟩,
  ⟨22170, .support (SupportBatch78.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok7 (by rfl) (by rfl))⟩,
  ⟨22177, .support (SupportBatch78.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok7 (by rfl) (by rfl))⟩,
  ⟨22185, .support (SupportBatch78.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok7 (by rfl) (by rfl))⟩,
  ⟨22186, .support (SupportBatch78.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok7 (by rfl) (by rfl))⟩,
  ⟨22188, .support (SupportBatch78.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok8 (by rfl) (by rfl))⟩,
  ⟨22192, .support (SupportBatch78.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok8 (by rfl) (by rfl))⟩,
  ⟨22193, .support (SupportBatch78.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok8 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block397.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block397.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes397
