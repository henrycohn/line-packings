module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block406
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch79
public import LinePackings.Certificates.Cases.Order12.SupportBatch80

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes406
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨22689, .support (SupportBatch79.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch79.ok23 (by rfl) (by rfl))⟩,
  ⟨22690, .support (SupportBatch79.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch79.ok23 (by rfl) (by rfl))⟩,
  ⟨22695, .support (SupportBatch79.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch79.ok23 (by rfl) (by rfl))⟩,
  ⟨22696, .support (SupportBatch79.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch79.ok24 (by rfl) (by rfl))⟩,
  ⟨22697, .support (SupportBatch79.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch79.ok24 (by rfl) (by rfl))⟩,
  ⟨22703, .support (SupportBatch79.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch79.ok24 (by rfl) (by rfl))⟩,
  ⟨22707, .support (SupportBatch79.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch79.ok25 (by rfl) (by rfl))⟩,
  ⟨22710, .support (SupportBatch79.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch79.ok25 (by rfl) (by rfl))⟩,
  ⟨22711, .support (SupportBatch79.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch79.ok26 (by rfl) (by rfl))⟩,
  ⟨22712, .support (SupportBatch79.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch79.ok26 (by rfl) (by rfl))⟩,
  ⟨22719, .support (SupportBatch79.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch79.ok26 (by rfl) (by rfl))⟩,
  ⟨22746, .support (SupportBatch79.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch79.ok27 (by rfl) (by rfl))⟩,
  ⟨22747, .support (SupportBatch79.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch79.ok27 (by rfl) (by rfl))⟩,
  ⟨22758, .support (SupportBatch80.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok0 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block406.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block406.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes406
