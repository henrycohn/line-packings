module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block378
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch74

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes378
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨21012, .support (SupportBatch74.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok34 (by rfl) (by rfl))⟩,
  ⟨21019, .support (SupportBatch74.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok34 (by rfl) (by rfl))⟩,
  ⟨21020, .support (SupportBatch74.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok35 (by rfl) (by rfl))⟩,
  ⟨21023, .support (SupportBatch74.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok35 (by rfl) (by rfl))⟩,
  ⟨21024, .support (SupportBatch74.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok35 (by rfl) (by rfl))⟩,
  ⟨21025, .support (SupportBatch74.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok35 (by rfl) (by rfl))⟩,
  ⟨21026, .support (SupportBatch74.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok36 (by rfl) (by rfl))⟩,
  ⟨21031, .support (SupportBatch74.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok36 (by rfl) (by rfl))⟩,
  ⟨21032, .support (SupportBatch74.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok36 (by rfl) (by rfl))⟩,
  ⟨21034, .support (SupportBatch74.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok36 (by rfl) (by rfl))⟩,
  ⟨21039, .support (SupportBatch74.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok37 (by rfl) (by rfl))⟩,
  ⟨21053, .support (SupportBatch74.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok37 (by rfl) (by rfl))⟩,
  ⟨21057, .support (SupportBatch74.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok37 (by rfl) (by rfl))⟩,
  ⟨21074, .support (SupportBatch74.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok38 (by rfl) (by rfl))⟩,
  ⟨21078, .support (SupportBatch74.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok38 (by rfl) (by rfl))⟩,
  ⟨21085, .support (SupportBatch74.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok39 (by rfl) (by rfl))⟩,
  ⟨21086, .support (SupportBatch74.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok39 (by rfl) (by rfl))⟩,
  ⟨21087, .support (SupportBatch74.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok39 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block378.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block378.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes378
