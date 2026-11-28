module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block358
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch71

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes358
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19828, .support (SupportBatch71.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok25 (by rfl) (by rfl))⟩,
  ⟨19829, .support (SupportBatch71.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok25 (by rfl) (by rfl))⟩,
  ⟨19830, .support (SupportBatch71.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok26 (by rfl) (by rfl))⟩,
  ⟨19831, .support (SupportBatch71.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok26 (by rfl) (by rfl))⟩,
  ⟨19833, .support (SupportBatch71.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok26 (by rfl) (by rfl))⟩,
  ⟨19834, .support (SupportBatch71.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok26 (by rfl) (by rfl))⟩,
  ⟨19839, .support (SupportBatch71.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok27 (by rfl) (by rfl))⟩,
  ⟨19840, .support (SupportBatch71.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok27 (by rfl) (by rfl))⟩,
  ⟨19845, .support (SupportBatch71.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok28 (by rfl) (by rfl))⟩,
  ⟨19846, .support (SupportBatch71.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok28 (by rfl) (by rfl))⟩,
  ⟨19847, .support (SupportBatch71.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok29 (by rfl) (by rfl))⟩,
  ⟨19848, .support (SupportBatch71.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok29 (by rfl) (by rfl))⟩,
  ⟨19849, .support (SupportBatch71.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok29 (by rfl) (by rfl))⟩,
  ⟨19850, .support (SupportBatch71.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok29 (by rfl) (by rfl))⟩,
  ⟨19852, .support (SupportBatch71.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok30 (by rfl) (by rfl))⟩,
  ⟨19853, .support (SupportBatch71.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok30 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block358.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block358.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes358
