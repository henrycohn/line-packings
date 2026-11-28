module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block421
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch82
public import LinePackings.Certificates.Cases.Order12.SupportBatch83

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes421
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨23822, .support (SupportBatch82.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok27 (by rfl) (by rfl))⟩,
  ⟨23823, .support (SupportBatch82.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok28 (by rfl) (by rfl))⟩,
  ⟨23825, .support (SupportBatch82.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok28 (by rfl) (by rfl))⟩,
  ⟨23827, .support (SupportBatch82.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok28 (by rfl) (by rfl))⟩,
  ⟨23828, .support (SupportBatch82.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok28 (by rfl) (by rfl))⟩,
  ⟨23831, .support (SupportBatch82.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok29 (by rfl) (by rfl))⟩,
  ⟨23833, .support (SupportBatch82.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok29 (by rfl) (by rfl))⟩,
  ⟨23834, .support (SupportBatch82.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok30 (by rfl) (by rfl))⟩,
  ⟨23836, .support (SupportBatch82.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok30 (by rfl) (by rfl))⟩,
  ⟨23841, .support (SupportBatch83.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok0 (by rfl) (by rfl))⟩,
  ⟨23842, .support (SupportBatch83.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok0 (by rfl) (by rfl))⟩,
  ⟨23843, .support (SupportBatch83.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok0 (by rfl) (by rfl))⟩,
  ⟨23847, .support (SupportBatch83.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok0 (by rfl) (by rfl))⟩,
  ⟨23850, .support (SupportBatch83.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok1 (by rfl) (by rfl))⟩,
  ⟨23851, .support (SupportBatch83.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok1 (by rfl) (by rfl))⟩,
  ⟨23852, .support (SupportBatch83.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok1 (by rfl) (by rfl))⟩,
  ⟨23854, .support (SupportBatch83.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok1 (by rfl) (by rfl))⟩,
  ⟨23855, .support (SupportBatch83.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok2 (by rfl) (by rfl))⟩,
  ⟨23861, .support (SupportBatch83.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok2 (by rfl) (by rfl))⟩,
  ⟨23863, .support (SupportBatch83.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok2 (by rfl) (by rfl))⟩,
  ⟨23865, .support (SupportBatch83.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok3 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block421.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block421.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes421
