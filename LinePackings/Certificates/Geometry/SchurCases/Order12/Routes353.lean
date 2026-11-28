module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block353
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch70
public import LinePackings.Certificates.Cases.Order12.SupportBatch71

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes353
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19671, .support (SupportBatch70.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok31 (by rfl) (by rfl))⟩,
  ⟨19673, .support (SupportBatch70.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok31 (by rfl) (by rfl))⟩,
  ⟨19674, .support (SupportBatch70.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok31 (by rfl) (by rfl))⟩,
  ⟨19675, .support (SupportBatch70.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok32 (by rfl) (by rfl))⟩,
  ⟨19676, .support (SupportBatch70.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok32 (by rfl) (by rfl))⟩,
  ⟨19677, .support (SupportBatch70.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok32 (by rfl) (by rfl))⟩,
  ⟨19680, .support (SupportBatch70.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok32 (by rfl) (by rfl))⟩,
  ⟨19681, .support (SupportBatch70.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok33 (by rfl) (by rfl))⟩,
  ⟨19682, .support (SupportBatch70.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok33 (by rfl) (by rfl))⟩,
  ⟨19683, .support (SupportBatch70.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok33 (by rfl) (by rfl))⟩,
  ⟨19684, .support (SupportBatch70.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok33 (by rfl) (by rfl))⟩,
  ⟨19685, .support (SupportBatch70.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok34 (by rfl) (by rfl))⟩,
  ⟨19687, .support (SupportBatch70.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok34 (by rfl) (by rfl))⟩,
  ⟨19688, .support (SupportBatch70.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok34 (by rfl) (by rfl))⟩,
  ⟨19690, .support (SupportBatch70.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok35 (by rfl) (by rfl))⟩,
  ⟨19691, .support (SupportBatch70.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok35 (by rfl) (by rfl))⟩,
  ⟨19692, .support (SupportBatch70.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok35 (by rfl) (by rfl))⟩,
  ⟨19693, .support (SupportBatch70.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok35 (by rfl) (by rfl))⟩,
  ⟨19694, .support (SupportBatch70.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok36 (by rfl) (by rfl))⟩,
  ⟨19695, .support (SupportBatch70.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok36 (by rfl) (by rfl))⟩,
  ⟨19696, .support (SupportBatch70.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok36 (by rfl) (by rfl))⟩,
  ⟨19697, .support (SupportBatch70.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok36 (by rfl) (by rfl))⟩,
  ⟨19698, .support (SupportBatch70.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok37 (by rfl) (by rfl))⟩,
  ⟨19699, .support (SupportBatch70.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok37 (by rfl) (by rfl))⟩,
  ⟨19700, .support (SupportBatch70.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok37 (by rfl) (by rfl))⟩,
  ⟨19701, .support (SupportBatch71.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok0 (by rfl) (by rfl))⟩,
  ⟨19702, .support (SupportBatch71.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok0 (by rfl) (by rfl))⟩,
  ⟨19703, .support (SupportBatch71.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok0 (by rfl) (by rfl))⟩,
  ⟨19704, .support (SupportBatch71.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok0 (by rfl) (by rfl))⟩,
  ⟨19705, .support (SupportBatch71.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok1 (by rfl) (by rfl))⟩,
  ⟨19707, .support (SupportBatch71.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok1 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block353.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block353.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes353
