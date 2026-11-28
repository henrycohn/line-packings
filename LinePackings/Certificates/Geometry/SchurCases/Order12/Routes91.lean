module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block91
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch21

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes91
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨6035, .support (SupportBatch21.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok39 (by rfl) (by rfl))⟩,
  ⟨6036, .support (SupportBatch21.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok39 (by rfl) (by rfl))⟩,
  ⟨6037, .support (SupportBatch21.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok39 (by rfl) (by rfl))⟩,
  ⟨6038, .support (SupportBatch21.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok40 (by rfl) (by rfl))⟩,
  ⟨6039, .support (SupportBatch21.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok40 (by rfl) (by rfl))⟩,
  ⟨6040, .support (SupportBatch21.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok40 (by rfl) (by rfl))⟩,
  ⟨6042, .support (SupportBatch21.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok40 (by rfl) (by rfl))⟩,
  ⟨6043, .support (SupportBatch21.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok41 (by rfl) (by rfl))⟩,
  ⟨6044, .support (SupportBatch21.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok41 (by rfl) (by rfl))⟩,
  ⟨6045, .support (SupportBatch21.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok41 (by rfl) (by rfl))⟩,
  ⟨6046, .support (SupportBatch21.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok41 (by rfl) (by rfl))⟩,
  ⟨6048, .support (SupportBatch21.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok42 (by rfl) (by rfl))⟩,
  ⟨6049, .support (SupportBatch21.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok42 (by rfl) (by rfl))⟩,
  ⟨6050, .support (SupportBatch21.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok42 (by rfl) (by rfl))⟩,
  ⟨6054, .support (SupportBatch21.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok42 (by rfl) (by rfl))⟩,
  ⟨6055, .support (SupportBatch21.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok43 (by rfl) (by rfl))⟩,
  ⟨6056, .support (SupportBatch21.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok43 (by rfl) (by rfl))⟩,
  ⟨6057, .support (SupportBatch21.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok43 (by rfl) (by rfl))⟩,
  ⟨6058, .support (SupportBatch21.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok43 (by rfl) (by rfl))⟩,
  ⟨6059, .support (SupportBatch21.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok44 (by rfl) (by rfl))⟩,
  ⟨6060, .support (SupportBatch21.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok44 (by rfl) (by rfl))⟩,
  ⟨6061, .support (SupportBatch21.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok44 (by rfl) (by rfl))⟩,
  ⟨6062, .support (SupportBatch21.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok44 (by rfl) (by rfl))⟩,
  ⟨6063, .support (SupportBatch21.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok45 (by rfl) (by rfl))⟩,
  ⟨6066, .support (SupportBatch21.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok45 (by rfl) (by rfl))⟩,
  ⟨6067, .support (SupportBatch21.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok45 (by rfl) (by rfl))⟩,
  ⟨6069, .support (SupportBatch21.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok46 (by rfl) (by rfl))⟩,
  ⟨6072, .support (SupportBatch21.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok46 (by rfl) (by rfl))⟩,
  ⟨6073, .support (SupportBatch21.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok46 (by rfl) (by rfl))⟩,
  ⟨6074, .support (SupportBatch21.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok47 (by rfl) (by rfl))⟩,
  ⟨6076, .support (SupportBatch21.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block91.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block91.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes91
