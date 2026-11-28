module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block308
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch63

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes308
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18159, .support (SupportBatch63.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok24 (by rfl) (by rfl))⟩,
  ⟨18161, .support (SupportBatch63.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok25 (by rfl) (by rfl))⟩,
  ⟨18162, .support (SupportBatch63.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok25 (by rfl) (by rfl))⟩,
  ⟨18163, .support (SupportBatch63.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok25 (by rfl) (by rfl))⟩,
  ⟨18165, .support (SupportBatch63.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok25 (by rfl) (by rfl))⟩,
  ⟨18166, .support (SupportBatch63.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok26 (by rfl) (by rfl))⟩,
  ⟨18167, .support (SupportBatch63.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok26 (by rfl) (by rfl))⟩,
  ⟨18168, .support (SupportBatch63.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok26 (by rfl) (by rfl))⟩,
  ⟨18169, .support (SupportBatch63.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok26 (by rfl) (by rfl))⟩,
  ⟨18172, .support (SupportBatch63.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok27 (by rfl) (by rfl))⟩,
  ⟨18173, .support (SupportBatch63.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok27 (by rfl) (by rfl))⟩,
  ⟨18174, .support (SupportBatch63.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok27 (by rfl) (by rfl))⟩,
  ⟨18181, .support (SupportBatch63.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok29 (by rfl) (by rfl))⟩,
  ⟨18182, .support (SupportBatch63.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block308.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block308.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes308
