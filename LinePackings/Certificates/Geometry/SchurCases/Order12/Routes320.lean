module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block320
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch65

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes320
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18470, .support (SupportBatch65.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok11 (by rfl) (by rfl))⟩,
  ⟨18471, .support (SupportBatch65.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok11 (by rfl) (by rfl))⟩,
  ⟨18473, .support (SupportBatch65.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok11 (by rfl) (by rfl))⟩,
  ⟨18477, .support (SupportBatch65.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok11 (by rfl) (by rfl))⟩,
  ⟨18478, .support (SupportBatch65.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok12 (by rfl) (by rfl))⟩,
  ⟨18480, .support (SupportBatch65.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok12 (by rfl) (by rfl))⟩,
  ⟨18481, .support (SupportBatch65.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok12 (by rfl) (by rfl))⟩,
  ⟨18485, .support (SupportBatch65.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok12 (by rfl) (by rfl))⟩,
  ⟨18487, .support (SupportBatch65.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok13 (by rfl) (by rfl))⟩,
  ⟨18490, .support (SupportBatch65.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok13 (by rfl) (by rfl))⟩,
  ⟨18492, .support (SupportBatch65.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok13 (by rfl) (by rfl))⟩,
  ⟨18493, .support (SupportBatch65.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok13 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block320.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block320.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes320
