module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block367
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch73

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes367
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨20238, .support (SupportBatch73.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok2 (by rfl) (by rfl))⟩,
  ⟨20239, .support (SupportBatch73.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok3 (by rfl) (by rfl))⟩,
  ⟨20243, .support (SupportBatch73.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok3 (by rfl) (by rfl))⟩,
  ⟨20245, .support (SupportBatch73.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok3 (by rfl) (by rfl))⟩,
  ⟨20246, .support (SupportBatch73.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok3 (by rfl) (by rfl))⟩,
  ⟨20247, .support (SupportBatch73.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok4 (by rfl) (by rfl))⟩,
  ⟨20248, .support (SupportBatch73.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok4 (by rfl) (by rfl))⟩,
  ⟨20251, .support (SupportBatch73.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok4 (by rfl) (by rfl))⟩,
  ⟨20252, .support (SupportBatch73.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok4 (by rfl) (by rfl))⟩,
  ⟨20253, .support (SupportBatch73.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok5 (by rfl) (by rfl))⟩,
  ⟨20254, .support (SupportBatch73.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok5 (by rfl) (by rfl))⟩,
  ⟨20256, .support (SupportBatch73.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block367.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block367.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes367
