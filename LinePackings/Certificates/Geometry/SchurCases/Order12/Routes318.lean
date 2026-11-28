module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block318
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch65

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes318
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18422, .support (SupportBatch65.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok3 (by rfl) (by rfl))⟩,
  ⟨18423, .support (SupportBatch65.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok3 (by rfl) (by rfl))⟩,
  ⟨18425, .support (SupportBatch65.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok3 (by rfl) (by rfl))⟩,
  ⟨18426, .support (SupportBatch65.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok4 (by rfl) (by rfl))⟩,
  ⟨18430, .support (SupportBatch65.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok4 (by rfl) (by rfl))⟩,
  ⟨18432, .support (SupportBatch65.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok4 (by rfl) (by rfl))⟩,
  ⟨18433, .support (SupportBatch65.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok4 (by rfl) (by rfl))⟩,
  ⟨18435, .support (SupportBatch65.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok5 (by rfl) (by rfl))⟩,
  ⟨18436, .support (SupportBatch65.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok5 (by rfl) (by rfl))⟩,
  ⟨18437, .support (SupportBatch65.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok5 (by rfl) (by rfl))⟩,
  ⟨18438, .support (SupportBatch65.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok5 (by rfl) (by rfl))⟩,
  ⟨18439, .support (SupportBatch65.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok6 (by rfl) (by rfl))⟩,
  ⟨18441, .support (SupportBatch65.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok6 (by rfl) (by rfl))⟩,
  ⟨18443, .support (SupportBatch65.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok6 (by rfl) (by rfl))⟩,
  ⟨18444, .support (SupportBatch65.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok6 (by rfl) (by rfl))⟩,
  ⟨18445, .support (SupportBatch65.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block318.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block318.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes318
