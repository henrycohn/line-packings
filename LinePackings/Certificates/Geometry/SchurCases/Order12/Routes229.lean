module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block229
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch48

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes229
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨13046, .support (SupportBatch48.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok29 (by rfl) (by rfl))⟩,
  ⟨13047, .support (SupportBatch48.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok29 (by rfl) (by rfl))⟩,
  ⟨13048, .support (SupportBatch48.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok29 (by rfl) (by rfl))⟩,
  ⟨13049, .support (SupportBatch48.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok29 (by rfl) (by rfl))⟩,
  ⟨13051, .support (SupportBatch48.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok30 (by rfl) (by rfl))⟩,
  ⟨13052, .support (SupportBatch48.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok30 (by rfl) (by rfl))⟩,
  ⟨13053, .support (SupportBatch48.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok30 (by rfl) (by rfl))⟩,
  ⟨13054, .support (SupportBatch48.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok30 (by rfl) (by rfl))⟩,
  ⟨13055, .support (SupportBatch48.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok31 (by rfl) (by rfl))⟩,
  ⟨13056, .support (SupportBatch48.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok31 (by rfl) (by rfl))⟩,
  ⟨13058, .support (SupportBatch48.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok31 (by rfl) (by rfl))⟩,
  ⟨13059, .support (SupportBatch48.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok31 (by rfl) (by rfl))⟩,
  ⟨13060, .support (SupportBatch48.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok32 (by rfl) (by rfl))⟩,
  ⟨13061, .support (SupportBatch48.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok32 (by rfl) (by rfl))⟩,
  ⟨13062, .support (SupportBatch48.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok32 (by rfl) (by rfl))⟩,
  ⟨13063, .support (SupportBatch48.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok32 (by rfl) (by rfl))⟩,
  ⟨13064, .support (SupportBatch48.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok33 (by rfl) (by rfl))⟩,
  ⟨13065, .support (SupportBatch48.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok33 (by rfl) (by rfl))⟩,
  ⟨13066, .support (SupportBatch48.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok33 (by rfl) (by rfl))⟩,
  ⟨13067, .support (SupportBatch48.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok33 (by rfl) (by rfl))⟩,
  ⟨13068, .support (SupportBatch48.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok34 (by rfl) (by rfl))⟩,
  ⟨13071, .support (SupportBatch48.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok34 (by rfl) (by rfl))⟩,
  ⟨13072, .support (SupportBatch48.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok34 (by rfl) (by rfl))⟩,
  ⟨13073, .support (SupportBatch48.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok34 (by rfl) (by rfl))⟩,
  ⟨13074, .support (SupportBatch48.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block229.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block229.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes229
