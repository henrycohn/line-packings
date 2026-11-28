module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block368
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch73

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes368
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨20257, .support (SupportBatch73.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok5 (by rfl) (by rfl))⟩,
  ⟨20259, .support (SupportBatch73.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok6 (by rfl) (by rfl))⟩,
  ⟨20260, .support (SupportBatch73.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok6 (by rfl) (by rfl))⟩,
  ⟨20261, .support (SupportBatch73.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok6 (by rfl) (by rfl))⟩,
  ⟨20264, .support (SupportBatch73.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok6 (by rfl) (by rfl))⟩,
  ⟨20265, .support (SupportBatch73.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok7 (by rfl) (by rfl))⟩,
  ⟨20266, .support (SupportBatch73.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok7 (by rfl) (by rfl))⟩,
  ⟨20267, .support (SupportBatch73.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok7 (by rfl) (by rfl))⟩,
  ⟨20268, .support (SupportBatch73.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok7 (by rfl) (by rfl))⟩,
  ⟨20272, .support (SupportBatch73.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok8 (by rfl) (by rfl))⟩,
  ⟨20273, .support (SupportBatch73.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok8 (by rfl) (by rfl))⟩,
  ⟨20274, .support (SupportBatch73.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok8 (by rfl) (by rfl))⟩,
  ⟨20275, .support (SupportBatch73.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok8 (by rfl) (by rfl))⟩,
  ⟨20276, .support (SupportBatch73.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok9 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block368.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block368.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes368
