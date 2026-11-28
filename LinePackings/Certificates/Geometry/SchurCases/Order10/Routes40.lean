module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block40
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch4

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes40
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨3372, .support (SupportBatch4.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok36 (by rfl) (by rfl))⟩,
  ⟨3373, .support (SupportBatch4.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok37 (by rfl) (by rfl))⟩,
  ⟨3374, .support (SupportBatch4.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok37 (by rfl) (by rfl))⟩,
  ⟨3375, .support (SupportBatch4.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok37 (by rfl) (by rfl))⟩,
  ⟨3377, .support (SupportBatch4.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok37 (by rfl) (by rfl))⟩,
  ⟨3378, .support (SupportBatch4.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok38 (by rfl) (by rfl))⟩,
  ⟨3379, .positive (stress1Chunk_sound StressBatch0.ok9 3379 (by decide))⟩,
  ⟨3380, .support (SupportBatch4.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok38 (by rfl) (by rfl))⟩,
  ⟨3381, .support (SupportBatch4.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok38 (by rfl) (by rfl))⟩,
  ⟨3382, .support (SupportBatch4.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok38 (by rfl) (by rfl))⟩,
  ⟨3383, .support (SupportBatch4.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok39 (by rfl) (by rfl))⟩,
  ⟨3385, .support (SupportBatch4.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok39 (by rfl) (by rfl))⟩,
  ⟨3387, .support (SupportBatch4.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok39 (by rfl) (by rfl))⟩,
  ⟨3388, .support (SupportBatch4.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok40 (by rfl) (by rfl))⟩,
  ⟨3389, .support (SupportBatch4.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok40 (by rfl) (by rfl))⟩,
  ⟨3391, .support (SupportBatch4.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok40 (by rfl) (by rfl))⟩,
  ⟨3392, .support (SupportBatch4.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok40 (by rfl) (by rfl))⟩,
  ⟨3393, .support (SupportBatch4.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok41 (by rfl) (by rfl))⟩,
  ⟨3397, .support (SupportBatch4.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok41 (by rfl) (by rfl))⟩,
  ⟨3398, .support (SupportBatch4.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok41 (by rfl) (by rfl))⟩,
  ⟨3399, .support (SupportBatch4.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok42 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block40.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block40.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes40
