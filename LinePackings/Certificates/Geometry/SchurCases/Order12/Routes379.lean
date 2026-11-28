module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block379
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch74

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes379
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨21089, .support (SupportBatch74.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok39 (by rfl) (by rfl))⟩,
  ⟨21093, .support (SupportBatch74.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok40 (by rfl) (by rfl))⟩,
  ⟨21094, .support (SupportBatch74.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok40 (by rfl) (by rfl))⟩,
  ⟨21096, .support (SupportBatch74.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok40 (by rfl) (by rfl))⟩,
  ⟨21098, .support (SupportBatch74.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok40 (by rfl) (by rfl))⟩,
  ⟨21099, .support (SupportBatch74.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok41 (by rfl) (by rfl))⟩,
  ⟨21100, .support (SupportBatch74.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok41 (by rfl) (by rfl))⟩,
  ⟨21103, .support (SupportBatch74.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok41 (by rfl) (by rfl))⟩,
  ⟨21104, .support (SupportBatch74.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok41 (by rfl) (by rfl))⟩,
  ⟨21117, .support (SupportBatch74.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok43 (by rfl) (by rfl))⟩,
  ⟨21123, .support (SupportBatch74.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok43 (by rfl) (by rfl))⟩,
  ⟨21125, .support (SupportBatch74.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok44 (by rfl) (by rfl))⟩,
  ⟨21133, .support (SupportBatch74.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok44 (by rfl) (by rfl))⟩,
  ⟨21135, .support (SupportBatch74.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok44 (by rfl) (by rfl))⟩,
  ⟨21136, .support (SupportBatch74.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok44 (by rfl) (by rfl))⟩,
  ⟨21137, .support (SupportBatch74.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok45 (by rfl) (by rfl))⟩,
  ⟨21138, .support (SupportBatch74.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok45 (by rfl) (by rfl))⟩,
  ⟨21139, .support (SupportBatch74.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok45 (by rfl) (by rfl))⟩,
  ⟨21142, .support (SupportBatch74.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok45 (by rfl) (by rfl))⟩,
  ⟨21148, .support (SupportBatch74.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok46 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block379.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block379.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes379
