module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block340
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch68

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes340
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19180, .support (SupportBatch68.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok23 (by rfl) (by rfl))⟩,
  ⟨19182, .support (SupportBatch68.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok24 (by rfl) (by rfl))⟩,
  ⟨19184, .support (SupportBatch68.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok24 (by rfl) (by rfl))⟩,
  ⟨19185, .support (SupportBatch68.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok24 (by rfl) (by rfl))⟩,
  ⟨19186, .support (SupportBatch68.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok25 (by rfl) (by rfl))⟩,
  ⟨19187, .support (SupportBatch68.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok25 (by rfl) (by rfl))⟩,
  ⟨19188, .support (SupportBatch68.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok25 (by rfl) (by rfl))⟩,
  ⟨19190, .support (SupportBatch68.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok25 (by rfl) (by rfl))⟩,
  ⟨19194, .support (SupportBatch68.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok26 (by rfl) (by rfl))⟩,
  ⟨19195, .support (SupportBatch68.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok26 (by rfl) (by rfl))⟩,
  ⟨19197, .support (SupportBatch68.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok26 (by rfl) (by rfl))⟩,
  ⟨19199, .support (SupportBatch68.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok26 (by rfl) (by rfl))⟩,
  ⟨19200, .support (SupportBatch68.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok27 (by rfl) (by rfl))⟩,
  ⟨19201, .support (SupportBatch68.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok27 (by rfl) (by rfl))⟩,
  ⟨19203, .support (SupportBatch68.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok27 (by rfl) (by rfl))⟩,
  ⟨19206, .support (SupportBatch68.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok28 (by rfl) (by rfl))⟩,
  ⟨19207, .support (SupportBatch68.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok28 (by rfl) (by rfl))⟩,
  ⟨19208, .support (SupportBatch68.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok28 (by rfl) (by rfl))⟩,
  ⟨19210, .support (SupportBatch68.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block340.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block340.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes340
