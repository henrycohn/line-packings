module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block42
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch4
public import LinePackings.Certificates.Cases.Order10.SupportBatch5

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes42
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨3551, .support (SupportBatch4.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok49 (by rfl) (by rfl))⟩,
  ⟨3553, .support (SupportBatch4.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok49 (by rfl) (by rfl))⟩,
  ⟨3554, .support (SupportBatch4.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok49 (by rfl) (by rfl))⟩,
  ⟨3559, .support (SupportBatch4.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok49 (by rfl) (by rfl))⟩,
  ⟨3584, .support (SupportBatch5.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok0 (by rfl) (by rfl))⟩,
  ⟨3585, .positive (stress1Chunk_sound StressBatch0.ok9 3585 (by decide))⟩,
  ⟨3586, .support (SupportBatch5.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok0 (by rfl) (by rfl))⟩,
  ⟨3588, .support (SupportBatch5.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok0 (by rfl) (by rfl))⟩,
  ⟨3589, .support (SupportBatch5.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok0 (by rfl) (by rfl))⟩,
  ⟨3595, .support (SupportBatch5.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok1 (by rfl) (by rfl))⟩,
  ⟨3596, .support (SupportBatch5.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok1 (by rfl) (by rfl))⟩,
  ⟨3601, .support (SupportBatch5.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok1 (by rfl) (by rfl))⟩,
  ⟨3604, .support (SupportBatch5.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok1 (by rfl) (by rfl))⟩,
  ⟨3610, .support (SupportBatch5.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok2 (by rfl) (by rfl))⟩,
  ⟨3614, .support (SupportBatch5.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok2 (by rfl) (by rfl))⟩,
  ⟨3615, .support (SupportBatch5.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok2 (by rfl) (by rfl))⟩,
  ⟨3619, .support (SupportBatch5.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok2 (by rfl) (by rfl))⟩,
  ⟨3620, .support (SupportBatch5.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok3 (by rfl) (by rfl))⟩,
  ⟨3627, .support (SupportBatch5.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok3 (by rfl) (by rfl))⟩,
  ⟨3628, .support (SupportBatch5.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok3 (by rfl) (by rfl))⟩,
  ⟨3630, .support (SupportBatch5.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok3 (by rfl) (by rfl))⟩,
  ⟨3631, .support (SupportBatch5.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok4 (by rfl) (by rfl))⟩,
  ⟨3632, .support (SupportBatch5.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok4 (by rfl) (by rfl))⟩,
  ⟨3633, .support (SupportBatch5.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok4 (by rfl) (by rfl))⟩,
  ⟨3635, .support (SupportBatch5.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok4 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block42.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block42.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes42
