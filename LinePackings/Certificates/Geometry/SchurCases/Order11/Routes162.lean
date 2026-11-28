module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block162
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch47

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes162
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨23686, .support (SupportBatch47.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok35 (by rfl) (by rfl))⟩,
  ⟨23687, .support (SupportBatch47.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok36 (by rfl) (by rfl))⟩,
  ⟨23693, .support (SupportBatch47.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok36 (by rfl) (by rfl))⟩,
  ⟨23694, .support (SupportBatch47.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok36 (by rfl) (by rfl))⟩,
  ⟨23708, .support (SupportBatch47.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok36 (by rfl) (by rfl))⟩,
  ⟨23720, .support (SupportBatch47.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok37 (by rfl) (by rfl))⟩,
  ⟨23722, .support (SupportBatch47.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok37 (by rfl) (by rfl))⟩,
  ⟨23727, .support (SupportBatch47.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok37 (by rfl) (by rfl))⟩,
  ⟨23728, .support (SupportBatch47.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok37 (by rfl) (by rfl))⟩,
  ⟨23730, .support (SupportBatch47.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok38 (by rfl) (by rfl))⟩,
  ⟨23731, .support (SupportBatch47.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok38 (by rfl) (by rfl))⟩,
  ⟨23732, .support (SupportBatch47.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok38 (by rfl) (by rfl))⟩,
  ⟨23744, .support (SupportBatch47.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok38 (by rfl) (by rfl))⟩,
  ⟨23754, .support (SupportBatch47.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok39 (by rfl) (by rfl))⟩,
  ⟨23756, .support (SupportBatch47.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok39 (by rfl) (by rfl))⟩,
  ⟨23757, .support (SupportBatch47.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok39 (by rfl) (by rfl))⟩,
  ⟨23758, .support (SupportBatch47.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok39 (by rfl) (by rfl))⟩,
  ⟨23761, .support (SupportBatch47.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok40 (by rfl) (by rfl))⟩,
  ⟨23762, .support (SupportBatch47.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok40 (by rfl) (by rfl))⟩,
  ⟨23780, .support (SupportBatch47.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok40 (by rfl) (by rfl))⟩,
  ⟨23781, .support (SupportBatch47.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok41 (by rfl) (by rfl))⟩,
  ⟨23783, .support (SupportBatch47.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok41 (by rfl) (by rfl))⟩,
  ⟨23788, .support (SupportBatch47.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok41 (by rfl) (by rfl))⟩,
  ⟨23792, .support (SupportBatch47.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok41 (by rfl) (by rfl))⟩,
  ⟨23794, .support (SupportBatch47.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok42 (by rfl) (by rfl))⟩,
  ⟨23795, .support (SupportBatch47.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok42 (by rfl) (by rfl))⟩,
  ⟨23796, .support (SupportBatch47.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok42 (by rfl) (by rfl))⟩,
  ⟨23798, .support (SupportBatch47.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok43 (by rfl) (by rfl))⟩,
  ⟨23799, .support (SupportBatch47.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok43 (by rfl) (by rfl))⟩,
  ⟨23800, .support (SupportBatch47.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok43 (by rfl) (by rfl))⟩,
  ⟨23803, .support (SupportBatch47.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok43 (by rfl) (by rfl))⟩,
  ⟨23805, .support (SupportBatch47.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok44 (by rfl) (by rfl))⟩,
  ⟨23806, .support (SupportBatch47.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok44 (by rfl) (by rfl))⟩,
  ⟨23807, .support (SupportBatch47.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok44 (by rfl) (by rfl))⟩,
  ⟨23809, .support (SupportBatch47.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok44 (by rfl) (by rfl))⟩,
  ⟨23810, .support (SupportBatch47.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok45 (by rfl) (by rfl))⟩,
  ⟨23812, .support (SupportBatch47.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok45 (by rfl) (by rfl))⟩,
  ⟨23813, .support (SupportBatch47.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok45 (by rfl) (by rfl))⟩,
  ⟨23816, .support (SupportBatch47.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok45 (by rfl) (by rfl))⟩,
  ⟨23824, .support (SupportBatch47.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok46 (by rfl) (by rfl))⟩,
  ⟨23825, .support (SupportBatch47.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok46 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block162.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block162.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes162
