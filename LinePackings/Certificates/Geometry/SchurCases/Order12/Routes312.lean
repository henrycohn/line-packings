module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block312
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch64

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes312
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18262, .support (SupportBatch64.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok11 (by rfl) (by rfl))⟩,
  ⟨18263, .support (SupportBatch64.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok11 (by rfl) (by rfl))⟩,
  ⟨18269, .support (SupportBatch64.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok11 (by rfl) (by rfl))⟩,
  ⟨18270, .support (SupportBatch64.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok12 (by rfl) (by rfl))⟩,
  ⟨18271, .support (SupportBatch64.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok12 (by rfl) (by rfl))⟩,
  ⟨18272, .support (SupportBatch64.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok12 (by rfl) (by rfl))⟩,
  ⟨18274, .support (SupportBatch64.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok12 (by rfl) (by rfl))⟩,
  ⟨18275, .support (SupportBatch64.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok13 (by rfl) (by rfl))⟩,
  ⟨18276, .support (SupportBatch64.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok13 (by rfl) (by rfl))⟩,
  ⟨18278, .support (SupportBatch64.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok13 (by rfl) (by rfl))⟩,
  ⟨18279, .support (SupportBatch64.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok13 (by rfl) (by rfl))⟩,
  ⟨18280, .support (SupportBatch64.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok14 (by rfl) (by rfl))⟩,
  ⟨18281, .support (SupportBatch64.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok14 (by rfl) (by rfl))⟩,
  ⟨18282, .support (SupportBatch64.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok14 (by rfl) (by rfl))⟩,
  ⟨18284, .support (SupportBatch64.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok14 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block312.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block312.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes312
