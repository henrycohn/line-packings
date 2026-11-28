module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block212
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch45

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes212
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12366, .support (SupportBatch45.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok35 (by rfl) (by rfl))⟩,
  ⟨12369, .support (SupportBatch45.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok35 (by rfl) (by rfl))⟩,
  ⟨12372, .support (SupportBatch45.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok35 (by rfl) (by rfl))⟩,
  ⟨12373, .support (SupportBatch45.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok35 (by rfl) (by rfl))⟩,
  ⟨12374, .support (SupportBatch45.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok36 (by rfl) (by rfl))⟩,
  ⟨12375, .support (SupportBatch45.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok36 (by rfl) (by rfl))⟩,
  ⟨12376, .support (SupportBatch45.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok36 (by rfl) (by rfl))⟩,
  ⟨12377, .support (SupportBatch45.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok36 (by rfl) (by rfl))⟩,
  ⟨12378, .support (SupportBatch45.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok37 (by rfl) (by rfl))⟩,
  ⟨12379, .support (SupportBatch45.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok37 (by rfl) (by rfl))⟩,
  ⟨12380, .positive (stress1Chunk_sound StressBatch2.ok11 12380 (by decide))⟩,
  ⟨12381, .support (SupportBatch45.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok37 (by rfl) (by rfl))⟩,
  ⟨12382, .support (SupportBatch45.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok37 (by rfl) (by rfl))⟩,
  ⟨12383, .support (SupportBatch45.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok38 (by rfl) (by rfl))⟩,
  ⟨12384, .support (SupportBatch45.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok38 (by rfl) (by rfl))⟩,
  ⟨12385, .support (SupportBatch45.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok38 (by rfl) (by rfl))⟩,
  ⟨12386, .support (SupportBatch45.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok38 (by rfl) (by rfl))⟩,
  ⟨12387, .support (SupportBatch45.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok39 (by rfl) (by rfl))⟩,
  ⟨12388, .support (SupportBatch45.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok39 (by rfl) (by rfl))⟩,
  ⟨12389, .support (SupportBatch45.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok39 (by rfl) (by rfl))⟩,
  ⟨12390, .support (SupportBatch45.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok39 (by rfl) (by rfl))⟩,
  ⟨12391, .support (SupportBatch45.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok40 (by rfl) (by rfl))⟩,
  ⟨12392, .support (SupportBatch45.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok40 (by rfl) (by rfl))⟩,
  ⟨12393, .support (SupportBatch45.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok40 (by rfl) (by rfl))⟩,
  ⟨12394, .support (SupportBatch45.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok40 (by rfl) (by rfl))⟩,
  ⟨12395, .support (SupportBatch45.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok41 (by rfl) (by rfl))⟩,
  ⟨12396, .support (SupportBatch45.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok41 (by rfl) (by rfl))⟩,
  ⟨12398, .support (SupportBatch45.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok41 (by rfl) (by rfl))⟩,
  ⟨12399, .support (SupportBatch45.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok41 (by rfl) (by rfl))⟩,
  ⟨12400, .support (SupportBatch45.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok42 (by rfl) (by rfl))⟩,
  ⟨12401, .support (SupportBatch45.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok42 (by rfl) (by rfl))⟩,
  ⟨12402, .support (SupportBatch45.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok42 (by rfl) (by rfl))⟩,
  ⟨12403, .support (SupportBatch45.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok42 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block212.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block212.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes212
