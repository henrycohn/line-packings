module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block385
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch75

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes385
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨21551, .support (SupportBatch75.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok29 (by rfl) (by rfl))⟩,
  ⟨21552, .support (SupportBatch75.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok29 (by rfl) (by rfl))⟩,
  ⟨21553, .support (SupportBatch75.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok29 (by rfl) (by rfl))⟩,
  ⟨21555, .support (SupportBatch75.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok30 (by rfl) (by rfl))⟩,
  ⟨21556, .support (SupportBatch75.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok30 (by rfl) (by rfl))⟩,
  ⟨21557, .support (SupportBatch75.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok30 (by rfl) (by rfl))⟩,
  ⟨21558, .support (SupportBatch75.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok30 (by rfl) (by rfl))⟩,
  ⟨21561, .support (SupportBatch75.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok31 (by rfl) (by rfl))⟩,
  ⟨21562, .support (SupportBatch75.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok31 (by rfl) (by rfl))⟩,
  ⟨21563, .support (SupportBatch75.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok31 (by rfl) (by rfl))⟩,
  ⟨21564, .support (SupportBatch75.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok31 (by rfl) (by rfl))⟩,
  ⟨21565, .support (SupportBatch75.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok32 (by rfl) (by rfl))⟩,
  ⟨21566, .support (SupportBatch75.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok32 (by rfl) (by rfl))⟩,
  ⟨21568, .support (SupportBatch75.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok32 (by rfl) (by rfl))⟩,
  ⟨21570, .support (SupportBatch75.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok32 (by rfl) (by rfl))⟩,
  ⟨21573, .support (SupportBatch75.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok33 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block385.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block385.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes385
