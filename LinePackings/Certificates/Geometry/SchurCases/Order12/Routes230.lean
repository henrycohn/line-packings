module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block230
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch48

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes230
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨13075, .support (SupportBatch48.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok35 (by rfl) (by rfl))⟩,
  ⟨13077, .support (SupportBatch48.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok35 (by rfl) (by rfl))⟩,
  ⟨13078, .support (SupportBatch48.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok35 (by rfl) (by rfl))⟩,
  ⟨13079, .support (SupportBatch48.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok36 (by rfl) (by rfl))⟩,
  ⟨13080, .support (SupportBatch48.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok36 (by rfl) (by rfl))⟩,
  ⟨13081, .support (SupportBatch48.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok36 (by rfl) (by rfl))⟩,
  ⟨13082, .support (SupportBatch48.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok36 (by rfl) (by rfl))⟩,
  ⟨13083, .support (SupportBatch48.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok37 (by rfl) (by rfl))⟩,
  ⟨13084, .support (SupportBatch48.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok37 (by rfl) (by rfl))⟩,
  ⟨13085, .support (SupportBatch48.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok37 (by rfl) (by rfl))⟩,
  ⟨13087, .support (SupportBatch48.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok37 (by rfl) (by rfl))⟩,
  ⟨13091, .support (SupportBatch48.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok38 (by rfl) (by rfl))⟩,
  ⟨13093, .support (SupportBatch48.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok38 (by rfl) (by rfl))⟩,
  ⟨13095, .support (SupportBatch48.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok38 (by rfl) (by rfl))⟩,
  ⟨13096, .support (SupportBatch48.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok38 (by rfl) (by rfl))⟩,
  ⟨13097, .support (SupportBatch48.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok39 (by rfl) (by rfl))⟩,
  ⟨13099, .support (SupportBatch48.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok39 (by rfl) (by rfl))⟩,
  ⟨13103, .support (SupportBatch48.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok39 (by rfl) (by rfl))⟩,
  ⟨13105, .support (SupportBatch48.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok39 (by rfl) (by rfl))⟩,
  ⟨13107, .support (SupportBatch48.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok40 (by rfl) (by rfl))⟩,
  ⟨13110, .support (SupportBatch48.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok40 (by rfl) (by rfl))⟩,
  ⟨13111, .support (SupportBatch48.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok40 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block230.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block230.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes230
