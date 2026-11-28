module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block357
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch71

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes357
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19810, .support (SupportBatch71.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok22 (by rfl) (by rfl))⟩,
  ⟨19811, .support (SupportBatch71.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok22 (by rfl) (by rfl))⟩,
  ⟨19814, .support (SupportBatch71.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok22 (by rfl) (by rfl))⟩,
  ⟨19815, .support (SupportBatch71.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok22 (by rfl) (by rfl))⟩,
  ⟨19816, .support (SupportBatch71.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok23 (by rfl) (by rfl))⟩,
  ⟨19817, .support (SupportBatch71.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok23 (by rfl) (by rfl))⟩,
  ⟨19818, .support (SupportBatch71.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok23 (by rfl) (by rfl))⟩,
  ⟨19819, .support (SupportBatch71.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok23 (by rfl) (by rfl))⟩,
  ⟨19820, .support (SupportBatch71.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok24 (by rfl) (by rfl))⟩,
  ⟨19821, .support (SupportBatch71.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok24 (by rfl) (by rfl))⟩,
  ⟨19822, .support (SupportBatch71.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok24 (by rfl) (by rfl))⟩,
  ⟨19823, .support (SupportBatch71.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok24 (by rfl) (by rfl))⟩,
  ⟨19824, .support (SupportBatch71.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok25 (by rfl) (by rfl))⟩,
  ⟨19827, .support (SupportBatch71.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok25 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block357.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block357.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes357
