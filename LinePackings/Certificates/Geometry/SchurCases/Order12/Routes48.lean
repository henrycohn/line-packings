module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block48
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch12

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes48
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨3694, .support (SupportBatch12.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok38 (by rfl) (by rfl))⟩,
  ⟨3695, .support (SupportBatch12.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok39 (by rfl) (by rfl))⟩,
  ⟨3696, .support (SupportBatch12.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok39 (by rfl) (by rfl))⟩,
  ⟨3697, .support (SupportBatch12.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok39 (by rfl) (by rfl))⟩,
  ⟨3698, .support (SupportBatch12.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok39 (by rfl) (by rfl))⟩,
  ⟨3699, .support (SupportBatch12.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok40 (by rfl) (by rfl))⟩,
  ⟨3700, .support (SupportBatch12.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok40 (by rfl) (by rfl))⟩,
  ⟨3702, .support (SupportBatch12.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok40 (by rfl) (by rfl))⟩,
  ⟨3703, .support (SupportBatch12.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok41 (by rfl) (by rfl))⟩,
  ⟨3704, .support (SupportBatch12.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok41 (by rfl) (by rfl))⟩,
  ⟨3707, .support (SupportBatch12.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok41 (by rfl) (by rfl))⟩,
  ⟨3708, .support (SupportBatch12.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok42 (by rfl) (by rfl))⟩,
  ⟨3709, .support (SupportBatch12.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok42 (by rfl) (by rfl))⟩,
  ⟨3710, .support (SupportBatch12.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok42 (by rfl) (by rfl))⟩,
  ⟨3711, .support (SupportBatch12.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok42 (by rfl) (by rfl))⟩,
  ⟨3713, .support (SupportBatch12.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok43 (by rfl) (by rfl))⟩,
  ⟨3714, .support (SupportBatch12.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok43 (by rfl) (by rfl))⟩,
  ⟨3718, .support (SupportBatch12.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok43 (by rfl) (by rfl))⟩,
  ⟨3719, .support (SupportBatch12.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok44 (by rfl) (by rfl))⟩,
  ⟨3720, .support (SupportBatch12.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok44 (by rfl) (by rfl))⟩,
  ⟨3730, .support (SupportBatch12.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok44 (by rfl) (by rfl))⟩,
  ⟨3731, .support (SupportBatch12.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok44 (by rfl) (by rfl))⟩,
  ⟨3732, .support (SupportBatch12.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok45 (by rfl) (by rfl))⟩,
  ⟨3733, .support (SupportBatch12.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok45 (by rfl) (by rfl))⟩,
  ⟨3734, .support (SupportBatch12.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok45 (by rfl) (by rfl))⟩,
  ⟨3735, .support (SupportBatch12.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok45 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block48.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block48.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes48
