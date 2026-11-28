module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block343
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch69

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes343
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19275, .support (SupportBatch69.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok5 (by rfl) (by rfl))⟩,
  ⟨19276, .support (SupportBatch69.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok6 (by rfl) (by rfl))⟩,
  ⟨19277, .support (SupportBatch69.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok6 (by rfl) (by rfl))⟩,
  ⟨19281, .support (SupportBatch69.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok6 (by rfl) (by rfl))⟩,
  ⟨19282, .support (SupportBatch69.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok6 (by rfl) (by rfl))⟩,
  ⟨19284, .support (SupportBatch69.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok7 (by rfl) (by rfl))⟩,
  ⟨19285, .support (SupportBatch69.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok7 (by rfl) (by rfl))⟩,
  ⟨19286, .support (SupportBatch69.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok7 (by rfl) (by rfl))⟩,
  ⟨19287, .support (SupportBatch69.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok7 (by rfl) (by rfl))⟩,
  ⟨19291, .support (SupportBatch69.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok8 (by rfl) (by rfl))⟩,
  ⟨19292, .support (SupportBatch69.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok8 (by rfl) (by rfl))⟩,
  ⟨19299, .support (SupportBatch69.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok9 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block343.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block343.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes343
