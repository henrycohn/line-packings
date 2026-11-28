module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block258
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch54

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes258
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15079, .support (SupportBatch54.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok24 (by rfl) (by rfl))⟩,
  ⟨15080, .support (SupportBatch54.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok24 (by rfl) (by rfl))⟩,
  ⟨15082, .support (SupportBatch54.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok24 (by rfl) (by rfl))⟩,
  ⟨15083, .support (SupportBatch54.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok25 (by rfl) (by rfl))⟩,
  ⟨15084, .support (SupportBatch54.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok25 (by rfl) (by rfl))⟩,
  ⟨15085, .support (SupportBatch54.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok25 (by rfl) (by rfl))⟩,
  ⟨15086, .support (SupportBatch54.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok25 (by rfl) (by rfl))⟩,
  ⟨15087, .support (SupportBatch54.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok26 (by rfl) (by rfl))⟩,
  ⟨15089, .support (SupportBatch54.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok26 (by rfl) (by rfl))⟩,
  ⟨15090, .support (SupportBatch54.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok26 (by rfl) (by rfl))⟩,
  ⟨15097, .support (SupportBatch54.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok26 (by rfl) (by rfl))⟩,
  ⟨15098, .support (SupportBatch54.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok27 (by rfl) (by rfl))⟩,
  ⟨15099, .support (SupportBatch54.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok27 (by rfl) (by rfl))⟩,
  ⟨15100, .support (SupportBatch54.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok27 (by rfl) (by rfl))⟩,
  ⟨15101, .support (SupportBatch54.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok27 (by rfl) (by rfl))⟩,
  ⟨15103, .support (SupportBatch54.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok28 (by rfl) (by rfl))⟩,
  ⟨15104, .support (SupportBatch54.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok28 (by rfl) (by rfl))⟩,
  ⟨15106, .support (SupportBatch54.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok28 (by rfl) (by rfl))⟩,
  ⟨15107, .support (SupportBatch54.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok28 (by rfl) (by rfl))⟩,
  ⟨15108, .support (SupportBatch54.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok29 (by rfl) (by rfl))⟩,
  ⟨15110, .support (SupportBatch54.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok29 (by rfl) (by rfl))⟩,
  ⟨15112, .support (SupportBatch54.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok29 (by rfl) (by rfl))⟩,
  ⟨15113, .support (SupportBatch54.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok29 (by rfl) (by rfl))⟩,
  ⟨15114, .support (SupportBatch54.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok30 (by rfl) (by rfl))⟩,
  ⟨15115, .support (SupportBatch54.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok30 (by rfl) (by rfl))⟩,
  ⟨15116, .support (SupportBatch54.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok30 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block258.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block258.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes258
