module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block317
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch65

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes317
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18405, .support (SupportBatch65.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok0 (by rfl) (by rfl))⟩,
  ⟨18406, .support (SupportBatch65.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok0 (by rfl) (by rfl))⟩,
  ⟨18408, .support (SupportBatch65.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok0 (by rfl) (by rfl))⟩,
  ⟨18409, .support (SupportBatch65.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok0 (by rfl) (by rfl))⟩,
  ⟨18410, .support (SupportBatch65.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok1 (by rfl) (by rfl))⟩,
  ⟨18411, .support (SupportBatch65.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok1 (by rfl) (by rfl))⟩,
  ⟨18413, .support (SupportBatch65.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok1 (by rfl) (by rfl))⟩,
  ⟨18414, .support (SupportBatch65.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok1 (by rfl) (by rfl))⟩,
  ⟨18415, .support (SupportBatch65.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok2 (by rfl) (by rfl))⟩,
  ⟨18417, .support (SupportBatch65.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok2 (by rfl) (by rfl))⟩,
  ⟨18418, .support (SupportBatch65.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok2 (by rfl) (by rfl))⟩,
  ⟨18420, .support (SupportBatch65.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok2 (by rfl) (by rfl))⟩,
  ⟨18421, .support (SupportBatch65.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok3 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block317.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block317.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes317
