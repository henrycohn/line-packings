module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block86
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes86
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨11109, .support (SupportBatch9.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok27 (by rfl) (by rfl))⟩,
  ⟨11110, .support (SupportBatch9.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok27 (by rfl) (by rfl))⟩,
  ⟨11148, .support (SupportBatch9.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok27 (by rfl) (by rfl))⟩,
  ⟨11149, .support (SupportBatch9.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok27 (by rfl) (by rfl))⟩,
  ⟨11150, .support (SupportBatch9.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok28 (by rfl) (by rfl))⟩,
  ⟨11152, .support (SupportBatch9.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok28 (by rfl) (by rfl))⟩,
  ⟨11160, .support (SupportBatch9.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok28 (by rfl) (by rfl))⟩,
  ⟨11166, .support (SupportBatch9.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok28 (by rfl) (by rfl))⟩,
  ⟨11168, .support (SupportBatch9.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok29 (by rfl) (by rfl))⟩,
  ⟨11174, .support (SupportBatch9.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok29 (by rfl) (by rfl))⟩,
  ⟨11175, .support (SupportBatch9.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok29 (by rfl) (by rfl))⟩,
  ⟨11184, .support (SupportBatch9.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok29 (by rfl) (by rfl))⟩,
  ⟨11185, .support (SupportBatch9.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok30 (by rfl) (by rfl))⟩,
  ⟨11205, .support (SupportBatch9.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok30 (by rfl) (by rfl))⟩,
  ⟨11216, .support (SupportBatch9.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok30 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block86.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block86.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes86
