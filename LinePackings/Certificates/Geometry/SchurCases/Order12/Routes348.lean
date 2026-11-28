module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block348
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch70

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes348
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19517, .support (SupportBatch70.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok2 (by rfl) (by rfl))⟩,
  ⟨19519, .support (SupportBatch70.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok2 (by rfl) (by rfl))⟩,
  ⟨19520, .support (SupportBatch70.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok3 (by rfl) (by rfl))⟩,
  ⟨19521, .support (SupportBatch70.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok3 (by rfl) (by rfl))⟩,
  ⟨19522, .support (SupportBatch70.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok3 (by rfl) (by rfl))⟩,
  ⟨19524, .support (SupportBatch70.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok3 (by rfl) (by rfl))⟩,
  ⟨19525, .support (SupportBatch70.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok4 (by rfl) (by rfl))⟩,
  ⟨19526, .support (SupportBatch70.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok4 (by rfl) (by rfl))⟩,
  ⟨19527, .support (SupportBatch70.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok4 (by rfl) (by rfl))⟩,
  ⟨19529, .support (SupportBatch70.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok4 (by rfl) (by rfl))⟩,
  ⟨19531, .support (SupportBatch70.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok5 (by rfl) (by rfl))⟩,
  ⟨19532, .support (SupportBatch70.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok5 (by rfl) (by rfl))⟩,
  ⟨19533, .support (SupportBatch70.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok5 (by rfl) (by rfl))⟩,
  ⟨19534, .support (SupportBatch70.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok5 (by rfl) (by rfl))⟩,
  ⟨19535, .support (SupportBatch70.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok6 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block348.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block348.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes348
