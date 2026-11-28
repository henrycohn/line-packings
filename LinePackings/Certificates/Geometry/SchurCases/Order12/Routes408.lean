module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block408
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch80

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes408
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨22920, .support (SupportBatch80.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok7 (by rfl) (by rfl))⟩,
  ⟨22921, .support (SupportBatch80.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok7 (by rfl) (by rfl))⟩,
  ⟨22923, .support (SupportBatch80.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok7 (by rfl) (by rfl))⟩,
  ⟨22941, .support (SupportBatch80.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok9 (by rfl) (by rfl))⟩,
  ⟨22943, .support (SupportBatch80.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok9 (by rfl) (by rfl))⟩,
  ⟨22944, .support (SupportBatch80.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok9 (by rfl) (by rfl))⟩,
  ⟨22948, .support (SupportBatch80.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok9 (by rfl) (by rfl))⟩,
  ⟨22949, .support (SupportBatch80.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok10 (by rfl) (by rfl))⟩,
  ⟨22950, .support (SupportBatch80.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok10 (by rfl) (by rfl))⟩,
  ⟨22951, .support (SupportBatch80.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok10 (by rfl) (by rfl))⟩,
  ⟨22953, .support (SupportBatch80.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok10 (by rfl) (by rfl))⟩,
  ⟨22954, .support (SupportBatch80.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok11 (by rfl) (by rfl))⟩,
  ⟨22955, .support (SupportBatch80.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok11 (by rfl) (by rfl))⟩,
  ⟨22956, .support (SupportBatch80.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok11 (by rfl) (by rfl))⟩,
  ⟨22957, .support (SupportBatch80.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok11 (by rfl) (by rfl))⟩,
  ⟨22958, .support (SupportBatch80.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok12 (by rfl) (by rfl))⟩,
  ⟨22959, .support (SupportBatch80.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok12 (by rfl) (by rfl))⟩,
  ⟨22962, .support (SupportBatch80.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok12 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block408.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block408.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes408
