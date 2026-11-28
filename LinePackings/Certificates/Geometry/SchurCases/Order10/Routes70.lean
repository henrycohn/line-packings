module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block70
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch7

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes70
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨6739, .support (SupportBatch7.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok42 (by rfl) (by rfl))⟩,
  ⟨6744, .support (SupportBatch7.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok43 (by rfl) (by rfl))⟩,
  ⟨6745, .support (SupportBatch7.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok44 (by rfl) (by rfl))⟩,
  ⟨6746, .support (SupportBatch7.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok44 (by rfl) (by rfl))⟩,
  ⟨6747, .support (SupportBatch7.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok44 (by rfl) (by rfl))⟩,
  ⟨6748, .support (SupportBatch7.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok44 (by rfl) (by rfl))⟩,
  ⟨6749, .support (SupportBatch7.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok45 (by rfl) (by rfl))⟩,
  ⟨6750, .support (SupportBatch7.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok45 (by rfl) (by rfl))⟩,
  ⟨6751, .support (SupportBatch7.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok45 (by rfl) (by rfl))⟩,
  ⟨6752, .support (SupportBatch7.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok45 (by rfl) (by rfl))⟩,
  ⟨6753, .support (SupportBatch7.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok46 (by rfl) (by rfl))⟩,
  ⟨6754, .support (SupportBatch7.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok46 (by rfl) (by rfl))⟩,
  ⟨6756, .support (SupportBatch7.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok46 (by rfl) (by rfl))⟩,
  ⟨6761, .support (SupportBatch7.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok46 (by rfl) (by rfl))⟩,
  ⟨6770, .support (SupportBatch7.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok47 (by rfl) (by rfl))⟩,
  ⟨6771, .support (SupportBatch7.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok47 (by rfl) (by rfl))⟩,
  ⟨6772, .support (SupportBatch7.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok47 (by rfl) (by rfl))⟩,
  ⟨6809, .support (SupportBatch7.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok48 (by rfl) (by rfl))⟩,
  ⟨6819, .support (SupportBatch7.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok48 (by rfl) (by rfl))⟩,
  ⟨6831, .support (SupportBatch7.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok49 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block70.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block70.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes70
