module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block319
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch65

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes319
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18446, .support (SupportBatch65.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok7 (by rfl) (by rfl))⟩,
  ⟨18447, .support (SupportBatch65.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok7 (by rfl) (by rfl))⟩,
  ⟨18448, .support (SupportBatch65.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok7 (by rfl) (by rfl))⟩,
  ⟨18449, .support (SupportBatch65.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok8 (by rfl) (by rfl))⟩,
  ⟨18450, .support (SupportBatch65.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok8 (by rfl) (by rfl))⟩,
  ⟨18452, .support (SupportBatch65.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok8 (by rfl) (by rfl))⟩,
  ⟨18453, .support (SupportBatch65.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok8 (by rfl) (by rfl))⟩,
  ⟨18455, .support (SupportBatch65.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok9 (by rfl) (by rfl))⟩,
  ⟨18456, .support (SupportBatch65.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok9 (by rfl) (by rfl))⟩,
  ⟨18457, .support (SupportBatch65.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok9 (by rfl) (by rfl))⟩,
  ⟨18463, .support (SupportBatch65.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok9 (by rfl) (by rfl))⟩,
  ⟨18465, .support (SupportBatch65.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok10 (by rfl) (by rfl))⟩,
  ⟨18466, .support (SupportBatch65.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok10 (by rfl) (by rfl))⟩,
  ⟨18467, .support (SupportBatch65.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok10 (by rfl) (by rfl))⟩,
  ⟨18468, .support (SupportBatch65.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block319.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block319.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes319
