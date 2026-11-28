module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block316
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch64

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes316
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18382, .support (SupportBatch64.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok30 (by rfl) (by rfl))⟩,
  ⟨18383, .support (SupportBatch64.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok31 (by rfl) (by rfl))⟩,
  ⟨18384, .support (SupportBatch64.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok31 (by rfl) (by rfl))⟩,
  ⟨18385, .support (SupportBatch64.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok31 (by rfl) (by rfl))⟩,
  ⟨18386, .support (SupportBatch64.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok31 (by rfl) (by rfl))⟩,
  ⟨18387, .support (SupportBatch64.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok32 (by rfl) (by rfl))⟩,
  ⟨18388, .support (SupportBatch64.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok32 (by rfl) (by rfl))⟩,
  ⟨18390, .support (SupportBatch64.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok32 (by rfl) (by rfl))⟩,
  ⟨18391, .support (SupportBatch64.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok32 (by rfl) (by rfl))⟩,
  ⟨18392, .support (SupportBatch64.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok33 (by rfl) (by rfl))⟩,
  ⟨18393, .support (SupportBatch64.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok33 (by rfl) (by rfl))⟩,
  ⟨18394, .support (SupportBatch64.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok33 (by rfl) (by rfl))⟩,
  ⟨18396, .support (SupportBatch64.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok33 (by rfl) (by rfl))⟩,
  ⟨18397, .support (SupportBatch64.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok34 (by rfl) (by rfl))⟩,
  ⟨18399, .support (SupportBatch64.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok34 (by rfl) (by rfl))⟩,
  ⟨18400, .support (SupportBatch64.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok34 (by rfl) (by rfl))⟩,
  ⟨18401, .support (SupportBatch64.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok34 (by rfl) (by rfl))⟩,
  ⟨18402, .support (SupportBatch64.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok35 (by rfl) (by rfl))⟩,
  ⟨18403, .support (SupportBatch64.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block316.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block316.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes316
