module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block470
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch93

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes470
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨30359, .support (SupportBatch93.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch93.ok24 (by rfl) (by rfl))⟩,
  ⟨30377, .support (SupportBatch93.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok26 (by rfl) (by rfl))⟩,
  ⟨30383, .support (SupportBatch93.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch93.ok27 (by rfl) (by rfl))⟩,
  ⟨30385, .support (SupportBatch93.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch93.ok28 (by rfl) (by rfl))⟩,
  ⟨30386, .support (SupportBatch93.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok28 (by rfl) (by rfl))⟩,
  ⟨30395, .support (SupportBatch93.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok29 (by rfl) (by rfl))⟩,
  ⟨30397, .support (SupportBatch93.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok29 (by rfl) (by rfl))⟩,
  ⟨30409, .support (SupportBatch93.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch93.ok30 (by rfl) (by rfl))⟩,
  ⟨30410, .support (SupportBatch93.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok30 (by rfl) (by rfl))⟩,
  ⟨30414, .support (SupportBatch93.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch93.ok30 (by rfl) (by rfl))⟩,
  ⟨30419, .support (SupportBatch93.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok31 (by rfl) (by rfl))⟩,
  ⟨30420, .support (SupportBatch93.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch93.ok31 (by rfl) (by rfl))⟩,
  ⟨30422, .support (SupportBatch93.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok31 (by rfl) (by rfl))⟩,
  ⟨30423, .support (SupportBatch93.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch93.ok31 (by rfl) (by rfl))⟩,
  ⟨30425, .support (SupportBatch93.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok32 (by rfl) (by rfl))⟩,
  ⟨30426, .support (SupportBatch93.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch93.ok32 (by rfl) (by rfl))⟩,
  ⟨30430, .support (SupportBatch93.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch93.ok32 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block470.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block470.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes470
