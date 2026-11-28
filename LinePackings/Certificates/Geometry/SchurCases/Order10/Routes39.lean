module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block39
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch4

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes39
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨3332, .support (SupportBatch4.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok32 (by rfl) (by rfl))⟩,
  ⟨3333, .support (SupportBatch4.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok32 (by rfl) (by rfl))⟩,
  ⟨3334, .support (SupportBatch4.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok33 (by rfl) (by rfl))⟩,
  ⟨3337, .support (SupportBatch4.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok33 (by rfl) (by rfl))⟩,
  ⟨3338, .support (SupportBatch4.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok33 (by rfl) (by rfl))⟩,
  ⟨3344, .support (SupportBatch4.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok33 (by rfl) (by rfl))⟩,
  ⟨3346, .support (SupportBatch4.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok34 (by rfl) (by rfl))⟩,
  ⟨3350, .support (SupportBatch4.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok34 (by rfl) (by rfl))⟩,
  ⟨3351, .support (SupportBatch4.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok34 (by rfl) (by rfl))⟩,
  ⟨3354, .support (SupportBatch4.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok34 (by rfl) (by rfl))⟩,
  ⟨3358, .support (SupportBatch4.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok35 (by rfl) (by rfl))⟩,
  ⟨3363, .support (SupportBatch4.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok35 (by rfl) (by rfl))⟩,
  ⟨3364, .support (SupportBatch4.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok35 (by rfl) (by rfl))⟩,
  ⟨3365, .positive (stress1Chunk_sound StressBatch0.ok9 3365 (by decide))⟩,
  ⟨3367, .support (SupportBatch4.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok35 (by rfl) (by rfl))⟩,
  ⟨3368, .support (SupportBatch4.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok36 (by rfl) (by rfl))⟩,
  ⟨3369, .support (SupportBatch4.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok36 (by rfl) (by rfl))⟩,
  ⟨3370, .support (SupportBatch4.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok36 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block39.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block39.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes39
