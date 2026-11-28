module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block352
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch70

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes352
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19631, .support (SupportBatch70.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok24 (by rfl) (by rfl))⟩,
  ⟨19632, .support (SupportBatch70.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok25 (by rfl) (by rfl))⟩,
  ⟨19633, .support (SupportBatch70.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok25 (by rfl) (by rfl))⟩,
  ⟨19635, .support (SupportBatch70.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok25 (by rfl) (by rfl))⟩,
  ⟨19636, .support (SupportBatch70.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok25 (by rfl) (by rfl))⟩,
  ⟨19638, .support (SupportBatch70.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok26 (by rfl) (by rfl))⟩,
  ⟨19639, .support (SupportBatch70.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok26 (by rfl) (by rfl))⟩,
  ⟨19645, .support (SupportBatch70.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok26 (by rfl) (by rfl))⟩,
  ⟨19646, .support (SupportBatch70.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok27 (by rfl) (by rfl))⟩,
  ⟨19648, .support (SupportBatch70.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok27 (by rfl) (by rfl))⟩,
  ⟨19652, .support (SupportBatch70.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok27 (by rfl) (by rfl))⟩,
  ⟨19653, .support (SupportBatch70.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok27 (by rfl) (by rfl))⟩,
  ⟨19656, .support (SupportBatch70.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok28 (by rfl) (by rfl))⟩,
  ⟨19657, .support (SupportBatch70.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok28 (by rfl) (by rfl))⟩,
  ⟨19658, .support (SupportBatch70.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok28 (by rfl) (by rfl))⟩,
  ⟨19659, .support (SupportBatch70.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok28 (by rfl) (by rfl))⟩,
  ⟨19660, .support (SupportBatch70.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok29 (by rfl) (by rfl))⟩,
  ⟨19661, .support (SupportBatch70.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok29 (by rfl) (by rfl))⟩,
  ⟨19663, .support (SupportBatch70.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok29 (by rfl) (by rfl))⟩,
  ⟨19664, .support (SupportBatch70.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok29 (by rfl) (by rfl))⟩,
  ⟨19665, .support (SupportBatch70.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok30 (by rfl) (by rfl))⟩,
  ⟨19666, .support (SupportBatch70.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok30 (by rfl) (by rfl))⟩,
  ⟨19667, .support (SupportBatch70.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok30 (by rfl) (by rfl))⟩,
  ⟨19668, .support (SupportBatch70.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok30 (by rfl) (by rfl))⟩,
  ⟨19669, .support (SupportBatch70.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok31 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block352.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block352.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes352
