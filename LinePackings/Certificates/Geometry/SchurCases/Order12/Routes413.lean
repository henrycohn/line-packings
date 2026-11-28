module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block413
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch81

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes413
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨23202, .support (SupportBatch81.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok9 (by rfl) (by rfl))⟩,
  ⟨23208, .support (SupportBatch81.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok10 (by rfl) (by rfl))⟩,
  ⟨23210, .support (SupportBatch81.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok10 (by rfl) (by rfl))⟩,
  ⟨23213, .support (SupportBatch81.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch81.ok10 (by rfl) (by rfl))⟩,
  ⟨23217, .support (SupportBatch81.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok10 (by rfl) (by rfl))⟩,
  ⟨23218, .support (SupportBatch81.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok11 (by rfl) (by rfl))⟩,
  ⟨23219, .support (SupportBatch81.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok11 (by rfl) (by rfl))⟩,
  ⟨23220, .support (SupportBatch81.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch81.ok11 (by rfl) (by rfl))⟩,
  ⟨23221, .support (SupportBatch81.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok11 (by rfl) (by rfl))⟩,
  ⟨23222, .support (SupportBatch81.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok12 (by rfl) (by rfl))⟩,
  ⟨23223, .support (SupportBatch81.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok12 (by rfl) (by rfl))⟩,
  ⟨23225, .support (SupportBatch81.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch81.ok12 (by rfl) (by rfl))⟩,
  ⟨23227, .support (SupportBatch81.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok13 (by rfl) (by rfl))⟩,
  ⟨23229, .support (SupportBatch81.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok13 (by rfl) (by rfl))⟩,
  ⟨23232, .support (SupportBatch81.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch81.ok13 (by rfl) (by rfl))⟩,
  ⟨23238, .support (SupportBatch81.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok13 (by rfl) (by rfl))⟩,
  ⟨23240, .support (SupportBatch81.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok14 (by rfl) (by rfl))⟩,
  ⟨23245, .support (SupportBatch81.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok14 (by rfl) (by rfl))⟩,
  ⟨23247, .support (SupportBatch81.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok14 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block413.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block413.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes413
