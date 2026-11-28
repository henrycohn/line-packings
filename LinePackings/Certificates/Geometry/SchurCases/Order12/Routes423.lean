module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block423
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch83

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes423
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨23941, .support (SupportBatch83.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok9 (by rfl) (by rfl))⟩,
  ⟨23942, .support (SupportBatch83.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok9 (by rfl) (by rfl))⟩,
  ⟨23944, .support (SupportBatch83.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok9 (by rfl) (by rfl))⟩,
  ⟨23947, .support (SupportBatch83.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok9 (by rfl) (by rfl))⟩,
  ⟨23948, .support (SupportBatch83.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok10 (by rfl) (by rfl))⟩,
  ⟨23949, .support (SupportBatch83.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok10 (by rfl) (by rfl))⟩,
  ⟨23950, .support (SupportBatch83.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok10 (by rfl) (by rfl))⟩,
  ⟨23957, .support (SupportBatch83.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok10 (by rfl) (by rfl))⟩,
  ⟨23959, .support (SupportBatch83.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok11 (by rfl) (by rfl))⟩,
  ⟨23962, .support (SupportBatch83.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok11 (by rfl) (by rfl))⟩,
  ⟨23964, .support (SupportBatch83.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok11 (by rfl) (by rfl))⟩,
  ⟨23966, .support (SupportBatch83.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok11 (by rfl) (by rfl))⟩,
  ⟨23969, .support (SupportBatch83.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok12 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block423.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block423.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes423
