module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block359
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch71

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes359
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19855, .support (SupportBatch71.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok30 (by rfl) (by rfl))⟩,
  ⟨19856, .support (SupportBatch71.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok31 (by rfl) (by rfl))⟩,
  ⟨19857, .support (SupportBatch71.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok31 (by rfl) (by rfl))⟩,
  ⟨19858, .support (SupportBatch71.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok31 (by rfl) (by rfl))⟩,
  ⟨19859, .support (SupportBatch71.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok31 (by rfl) (by rfl))⟩,
  ⟨19861, .support (SupportBatch71.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok32 (by rfl) (by rfl))⟩,
  ⟨19862, .support (SupportBatch71.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok32 (by rfl) (by rfl))⟩,
  ⟨19863, .support (SupportBatch71.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok32 (by rfl) (by rfl))⟩,
  ⟨19865, .support (SupportBatch71.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok32 (by rfl) (by rfl))⟩,
  ⟨19866, .support (SupportBatch71.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok33 (by rfl) (by rfl))⟩,
  ⟨19868, .support (SupportBatch71.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok33 (by rfl) (by rfl))⟩,
  ⟨19869, .support (SupportBatch71.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok33 (by rfl) (by rfl))⟩,
  ⟨19873, .support (SupportBatch71.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok33 (by rfl) (by rfl))⟩,
  ⟨19878, .support (SupportBatch71.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok34 (by rfl) (by rfl))⟩,
  ⟨19880, .support (SupportBatch71.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok34 (by rfl) (by rfl))⟩,
  ⟨19882, .support (SupportBatch71.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok34 (by rfl) (by rfl))⟩,
  ⟨19888, .support (SupportBatch71.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok34 (by rfl) (by rfl))⟩,
  ⟨19891, .support (SupportBatch71.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok35 (by rfl) (by rfl))⟩,
  ⟨19896, .support (SupportBatch71.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok35 (by rfl) (by rfl))⟩,
  ⟨19900, .support (SupportBatch71.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok35 (by rfl) (by rfl))⟩,
  ⟨19902, .support (SupportBatch71.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok35 (by rfl) (by rfl))⟩,
  ⟨19912, .support (SupportBatch71.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok36 (by rfl) (by rfl))⟩,
  ⟨19913, .support (SupportBatch71.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok36 (by rfl) (by rfl))⟩,
  ⟨19914, .support (SupportBatch71.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok36 (by rfl) (by rfl))⟩,
  ⟨19915, .support (SupportBatch71.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok36 (by rfl) (by rfl))⟩,
  ⟨19918, .support (SupportBatch71.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok37 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block359.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block359.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes359
