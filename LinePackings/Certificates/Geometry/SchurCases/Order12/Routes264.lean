module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block264
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch55

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes264
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15381, .support (SupportBatch55.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok25 (by rfl) (by rfl))⟩,
  ⟨15384, .support (SupportBatch55.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok25 (by rfl) (by rfl))⟩,
  ⟨15387, .support (SupportBatch55.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok25 (by rfl) (by rfl))⟩,
  ⟨15388, .support (SupportBatch55.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok26 (by rfl) (by rfl))⟩,
  ⟨15389, .support (SupportBatch55.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok26 (by rfl) (by rfl))⟩,
  ⟨15391, .support (SupportBatch55.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok26 (by rfl) (by rfl))⟩,
  ⟨15394, .support (SupportBatch55.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok26 (by rfl) (by rfl))⟩,
  ⟨15395, .support (SupportBatch55.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok27 (by rfl) (by rfl))⟩,
  ⟨15396, .support (SupportBatch55.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok27 (by rfl) (by rfl))⟩,
  ⟨15397, .support (SupportBatch55.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok27 (by rfl) (by rfl))⟩,
  ⟨15398, .support (SupportBatch55.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok27 (by rfl) (by rfl))⟩,
  ⟨15399, .support (SupportBatch55.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok28 (by rfl) (by rfl))⟩,
  ⟨15400, .support (SupportBatch55.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok28 (by rfl) (by rfl))⟩,
  ⟨15402, .support (SupportBatch55.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok28 (by rfl) (by rfl))⟩,
  ⟨15403, .support (SupportBatch55.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok28 (by rfl) (by rfl))⟩,
  ⟨15404, .support (SupportBatch55.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok29 (by rfl) (by rfl))⟩,
  ⟨15406, .support (SupportBatch55.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok29 (by rfl) (by rfl))⟩,
  ⟨15407, .support (SupportBatch55.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok29 (by rfl) (by rfl))⟩,
  ⟨15409, .support (SupportBatch55.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok29 (by rfl) (by rfl))⟩,
  ⟨15411, .support (SupportBatch55.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok30 (by rfl) (by rfl))⟩,
  ⟨15415, .support (SupportBatch55.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok30 (by rfl) (by rfl))⟩,
  ⟨15416, .support (SupportBatch55.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok30 (by rfl) (by rfl))⟩,
  ⟨15417, .support (SupportBatch55.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok30 (by rfl) (by rfl))⟩,
  ⟨15418, .support (SupportBatch55.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok31 (by rfl) (by rfl))⟩,
  ⟨15420, .support (SupportBatch55.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok31 (by rfl) (by rfl))⟩,
  ⟨15421, .support (SupportBatch55.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok31 (by rfl) (by rfl))⟩,
  ⟨15423, .support (SupportBatch55.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok31 (by rfl) (by rfl))⟩,
  ⟨15427, .support (SupportBatch55.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok32 (by rfl) (by rfl))⟩,
  ⟨15429, .support (SupportBatch55.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok32 (by rfl) (by rfl))⟩,
  ⟨15433, .support (SupportBatch55.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok32 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block264.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block264.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes264
