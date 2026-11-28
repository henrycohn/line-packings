module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block85
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes85
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨10863, .support (SupportBatch9.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok21 (by rfl) (by rfl))⟩,
  ⟨10971, .support (SupportBatch9.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok22 (by rfl) (by rfl))⟩,
  ⟨10976, .support (SupportBatch9.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok22 (by rfl) (by rfl))⟩,
  ⟨11049, .support (SupportBatch9.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok23 (by rfl) (by rfl))⟩,
  ⟨11050, .support (SupportBatch9.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok23 (by rfl) (by rfl))⟩,
  ⟨11051, .support (SupportBatch9.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok23 (by rfl) (by rfl))⟩,
  ⟨11052, .support (SupportBatch9.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok24 (by rfl) (by rfl))⟩,
  ⟨11053, .support (SupportBatch9.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok24 (by rfl) (by rfl))⟩,
  ⟨11069, .support (SupportBatch9.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok24 (by rfl) (by rfl))⟩,
  ⟨11075, .support (SupportBatch9.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok25 (by rfl) (by rfl))⟩,
  ⟨11078, .support (SupportBatch9.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok25 (by rfl) (by rfl))⟩,
  ⟨11087, .support (SupportBatch9.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok25 (by rfl) (by rfl))⟩,
  ⟨11089, .support (SupportBatch9.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok25 (by rfl) (by rfl))⟩,
  ⟨11094, .support (SupportBatch9.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok26 (by rfl) (by rfl))⟩,
  ⟨11098, .support (SupportBatch9.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok26 (by rfl) (by rfl))⟩,
  ⟨11101, .support (SupportBatch9.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok26 (by rfl) (by rfl))⟩,
  ⟨11107, .support (SupportBatch9.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok26 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block85.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block85.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes85
