module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block271
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch56
public import LinePackings.Certificates.Cases.Order12.SupportBatch57

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes271
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15689, .support (SupportBatch56.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok31 (by rfl) (by rfl))⟩,
  ⟨15690, .support (SupportBatch56.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok31 (by rfl) (by rfl))⟩,
  ⟨15691, .support (SupportBatch56.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok31 (by rfl) (by rfl))⟩,
  ⟨15692, .support (SupportBatch56.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok31 (by rfl) (by rfl))⟩,
  ⟨15693, .support (SupportBatch56.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok32 (by rfl) (by rfl))⟩,
  ⟨15694, .support (SupportBatch56.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok32 (by rfl) (by rfl))⟩,
  ⟨15695, .support (SupportBatch56.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok32 (by rfl) (by rfl))⟩,
  ⟨15696, .support (SupportBatch56.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok32 (by rfl) (by rfl))⟩,
  ⟨15698, .support (SupportBatch56.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok33 (by rfl) (by rfl))⟩,
  ⟨15699, .support (SupportBatch56.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok33 (by rfl) (by rfl))⟩,
  ⟨15700, .support (SupportBatch56.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok33 (by rfl) (by rfl))⟩,
  ⟨15702, .support (SupportBatch56.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok33 (by rfl) (by rfl))⟩,
  ⟨15703, .support (SupportBatch57.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok0 (by rfl) (by rfl))⟩,
  ⟨15704, .support (SupportBatch57.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok0 (by rfl) (by rfl))⟩,
  ⟨15705, .support (SupportBatch57.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok0 (by rfl) (by rfl))⟩,
  ⟨15707, .support (SupportBatch57.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok0 (by rfl) (by rfl))⟩,
  ⟨15708, .support (SupportBatch57.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok1 (by rfl) (by rfl))⟩,
  ⟨15709, .support (SupportBatch57.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok1 (by rfl) (by rfl))⟩,
  ⟨15711, .support (SupportBatch57.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok1 (by rfl) (by rfl))⟩,
  ⟨15712, .support (SupportBatch57.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok1 (by rfl) (by rfl))⟩,
  ⟨15713, .support (SupportBatch57.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok2 (by rfl) (by rfl))⟩,
  ⟨15716, .support (SupportBatch57.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok2 (by rfl) (by rfl))⟩,
  ⟨15717, .support (SupportBatch57.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok2 (by rfl) (by rfl))⟩,
  ⟨15718, .support (SupportBatch57.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok2 (by rfl) (by rfl))⟩,
  ⟨15719, .support (SupportBatch57.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok3 (by rfl) (by rfl))⟩,
  ⟨15720, .support (SupportBatch57.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok3 (by rfl) (by rfl))⟩,
  ⟨15721, .support (SupportBatch57.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok3 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block271.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block271.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes271
