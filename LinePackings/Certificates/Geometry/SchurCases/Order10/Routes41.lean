module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block41
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch4

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes41
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨3401, .support (SupportBatch4.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok42 (by rfl) (by rfl))⟩,
  ⟨3402, .support (SupportBatch4.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok42 (by rfl) (by rfl))⟩,
  ⟨3403, .support (SupportBatch4.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok42 (by rfl) (by rfl))⟩,
  ⟨3405, .support (SupportBatch4.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok43 (by rfl) (by rfl))⟩,
  ⟨3411, .support (SupportBatch4.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok43 (by rfl) (by rfl))⟩,
  ⟨3414, .support (SupportBatch4.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok43 (by rfl) (by rfl))⟩,
  ⟨3416, .support (SupportBatch4.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok43 (by rfl) (by rfl))⟩,
  ⟨3421, .support (SupportBatch4.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok44 (by rfl) (by rfl))⟩,
  ⟨3423, .support (SupportBatch4.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok44 (by rfl) (by rfl))⟩,
  ⟨3431, .support (SupportBatch4.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok44 (by rfl) (by rfl))⟩,
  ⟨3432, .support (SupportBatch4.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok44 (by rfl) (by rfl))⟩,
  ⟨3435, .support (SupportBatch4.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok45 (by rfl) (by rfl))⟩,
  ⟨3437, .support (SupportBatch4.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok45 (by rfl) (by rfl))⟩,
  ⟨3461, .support (SupportBatch4.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok45 (by rfl) (by rfl))⟩,
  ⟨3471, .support (SupportBatch4.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok46 (by rfl) (by rfl))⟩,
  ⟨3496, .support (SupportBatch4.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok46 (by rfl) (by rfl))⟩,
  ⟨3498, .support (SupportBatch4.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok46 (by rfl) (by rfl))⟩,
  ⟨3504, .support (SupportBatch4.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok46 (by rfl) (by rfl))⟩,
  ⟨3506, .support (SupportBatch4.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok47 (by rfl) (by rfl))⟩,
  ⟨3514, .support (SupportBatch4.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok47 (by rfl) (by rfl))⟩,
  ⟨3521, .support (SupportBatch4.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok47 (by rfl) (by rfl))⟩,
  ⟨3524, .support (SupportBatch4.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok47 (by rfl) (by rfl))⟩,
  ⟨3538, .positive (stress1Chunk_sound StressBatch0.ok9 3538 (by decide))⟩,
  ⟨3539, .support (SupportBatch4.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok48 (by rfl) (by rfl))⟩,
  ⟨3544, .support (SupportBatch4.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok48 (by rfl) (by rfl))⟩,
  ⟨3548, .support (SupportBatch4.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok48 (by rfl) (by rfl))⟩,
  ⟨3550, .support (SupportBatch4.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok48 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block41.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block41.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes41
