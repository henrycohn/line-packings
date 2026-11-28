module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block49
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch12
public import LinePackings.Certificates.Cases.Order12.SupportBatch13

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes49
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨3736, .support (SupportBatch12.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok46 (by rfl) (by rfl))⟩,
  ⟨3737, .support (SupportBatch12.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok46 (by rfl) (by rfl))⟩,
  ⟨3739, .support (SupportBatch12.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok46 (by rfl) (by rfl))⟩,
  ⟨3740, .support (SupportBatch12.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok46 (by rfl) (by rfl))⟩,
  ⟨3741, .support (SupportBatch12.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok47 (by rfl) (by rfl))⟩,
  ⟨3742, .support (SupportBatch12.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok47 (by rfl) (by rfl))⟩,
  ⟨3743, .support (SupportBatch12.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok47 (by rfl) (by rfl))⟩,
  ⟨3744, .support (SupportBatch12.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok47 (by rfl) (by rfl))⟩,
  ⟨3745, .support (SupportBatch12.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok48 (by rfl) (by rfl))⟩,
  ⟨3746, .support (SupportBatch12.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok48 (by rfl) (by rfl))⟩,
  ⟨3748, .support (SupportBatch12.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok48 (by rfl) (by rfl))⟩,
  ⟨3750, .support (SupportBatch12.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok48 (by rfl) (by rfl))⟩,
  ⟨3751, .support (SupportBatch12.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok49 (by rfl) (by rfl))⟩,
  ⟨3752, .support (SupportBatch12.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok49 (by rfl) (by rfl))⟩,
  ⟨3754, .support (SupportBatch12.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok49 (by rfl) (by rfl))⟩,
  ⟨3755, .support (SupportBatch12.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok49 (by rfl) (by rfl))⟩,
  ⟨3756, .support (SupportBatch13.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok0 (by rfl) (by rfl))⟩,
  ⟨3757, .support (SupportBatch13.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok0 (by rfl) (by rfl))⟩,
  ⟨3759, .support (SupportBatch13.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok0 (by rfl) (by rfl))⟩,
  ⟨3760, .support (SupportBatch13.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok0 (by rfl) (by rfl))⟩,
  ⟨3762, .support (SupportBatch13.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok1 (by rfl) (by rfl))⟩,
  ⟨3763, .support (SupportBatch13.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok1 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block49.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block49.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes49
