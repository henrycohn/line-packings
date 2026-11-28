module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block68
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch7

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes68
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨6350, .support (SupportBatch7.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok34 (by rfl) (by rfl))⟩,
  ⟨6353, .support (SupportBatch7.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok34 (by rfl) (by rfl))⟩,
  ⟨6356, .support (SupportBatch7.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok34 (by rfl) (by rfl))⟩,
  ⟨6364, .support (SupportBatch7.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok34 (by rfl) (by rfl))⟩,
  ⟨6368, .support (SupportBatch7.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok35 (by rfl) (by rfl))⟩,
  ⟨6374, .support (SupportBatch7.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok35 (by rfl) (by rfl))⟩,
  ⟨6378, .support (SupportBatch7.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok36 (by rfl) (by rfl))⟩,
  ⟨6384, .support (SupportBatch7.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok36 (by rfl) (by rfl))⟩,
  ⟨6471, .support (SupportBatch7.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok36 (by rfl) (by rfl))⟩,
  ⟨6480, .support (SupportBatch7.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok36 (by rfl) (by rfl))⟩,
  ⟨6486, .support (SupportBatch7.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok37 (by rfl) (by rfl))⟩,
  ⟨6500, .support (SupportBatch7.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok37 (by rfl) (by rfl))⟩,
  ⟨6632, .support (SupportBatch7.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok37 (by rfl) (by rfl))⟩,
  ⟨6635, .support (SupportBatch7.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok37 (by rfl) (by rfl))⟩,
  ⟨6642, .support (SupportBatch7.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok38 (by rfl) (by rfl))⟩,
  ⟨6649, .support (SupportBatch7.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok38 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block68.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block68.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes68
