module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block223
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch47

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes223
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12812, .support (SupportBatch47.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok23 (by rfl) (by rfl))⟩,
  ⟨12813, .support (SupportBatch47.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok23 (by rfl) (by rfl))⟩,
  ⟨12814, .support (SupportBatch47.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok23 (by rfl) (by rfl))⟩,
  ⟨12815, .support (SupportBatch47.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok24 (by rfl) (by rfl))⟩,
  ⟨12816, .support (SupportBatch47.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok24 (by rfl) (by rfl))⟩,
  ⟨12817, .support (SupportBatch47.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok24 (by rfl) (by rfl))⟩,
  ⟨12818, .support (SupportBatch47.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok24 (by rfl) (by rfl))⟩,
  ⟨12819, .support (SupportBatch47.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok25 (by rfl) (by rfl))⟩,
  ⟨12820, .support (SupportBatch47.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok25 (by rfl) (by rfl))⟩,
  ⟨12823, .support (SupportBatch47.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok25 (by rfl) (by rfl))⟩,
  ⟨12824, .support (SupportBatch47.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok25 (by rfl) (by rfl))⟩,
  ⟨12829, .support (SupportBatch47.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok26 (by rfl) (by rfl))⟩,
  ⟨12830, .support (SupportBatch47.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok26 (by rfl) (by rfl))⟩,
  ⟨12831, .support (SupportBatch47.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok26 (by rfl) (by rfl))⟩,
  ⟨12833, .support (SupportBatch47.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok26 (by rfl) (by rfl))⟩,
  ⟨12834, .support (SupportBatch47.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok27 (by rfl) (by rfl))⟩,
  ⟨12835, .support (SupportBatch47.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok27 (by rfl) (by rfl))⟩,
  ⟨12836, .support (SupportBatch47.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok27 (by rfl) (by rfl))⟩,
  ⟨12839, .support (SupportBatch47.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok27 (by rfl) (by rfl))⟩,
  ⟨12840, .support (SupportBatch47.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok28 (by rfl) (by rfl))⟩,
  ⟨12841, .support (SupportBatch47.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok28 (by rfl) (by rfl))⟩,
  ⟨12842, .support (SupportBatch47.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok28 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block223.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block223.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes223
