module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block185
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch52

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes185
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨29143, .support (SupportBatch52.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok32 (by rfl) (by rfl))⟩,
  ⟨29145, .support (SupportBatch52.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok32 (by rfl) (by rfl))⟩,
  ⟨29147, .support (SupportBatch52.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok32 (by rfl) (by rfl))⟩,
  ⟨29149, .support (SupportBatch52.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok33 (by rfl) (by rfl))⟩,
  ⟨29156, .support (SupportBatch52.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok33 (by rfl) (by rfl))⟩,
  ⟨29157, .support (SupportBatch52.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok33 (by rfl) (by rfl))⟩,
  ⟨29158, .support (SupportBatch52.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok33 (by rfl) (by rfl))⟩,
  ⟨29159, .support (SupportBatch52.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok34 (by rfl) (by rfl))⟩,
  ⟨29160, .support (SupportBatch52.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok34 (by rfl) (by rfl))⟩,
  ⟨29161, .support (SupportBatch52.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok34 (by rfl) (by rfl))⟩,
  ⟨29162, .support (SupportBatch52.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok34 (by rfl) (by rfl))⟩,
  ⟨29163, .support (SupportBatch52.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok35 (by rfl) (by rfl))⟩,
  ⟨29164, .support (SupportBatch52.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok35 (by rfl) (by rfl))⟩,
  ⟨29165, .support (SupportBatch52.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok35 (by rfl) (by rfl))⟩,
  ⟨29166, .support (SupportBatch52.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok35 (by rfl) (by rfl))⟩,
  ⟨29168, .support (SupportBatch52.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok36 (by rfl) (by rfl))⟩,
  ⟨29169, .support (SupportBatch52.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok36 (by rfl) (by rfl))⟩,
  ⟨29170, .support (SupportBatch52.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok36 (by rfl) (by rfl))⟩,
  ⟨29171, .support (SupportBatch52.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok37 (by rfl) (by rfl))⟩,
  ⟨29172, .support (SupportBatch52.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok37 (by rfl) (by rfl))⟩,
  ⟨29177, .support (SupportBatch52.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok37 (by rfl) (by rfl))⟩,
  ⟨29180, .support (SupportBatch52.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok38 (by rfl) (by rfl))⟩,
  ⟨29187, .support (SupportBatch52.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok38 (by rfl) (by rfl))⟩,
  ⟨29188, .support (SupportBatch52.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok38 (by rfl) (by rfl))⟩,
  ⟨29189, .support (SupportBatch52.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok38 (by rfl) (by rfl))⟩,
  ⟨29190, .support (SupportBatch52.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok39 (by rfl) (by rfl))⟩,
  ⟨29197, .support (SupportBatch52.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok39 (by rfl) (by rfl))⟩,
  ⟨29200, .support (SupportBatch52.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok39 (by rfl) (by rfl))⟩,
  ⟨29223, .support (SupportBatch52.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok40 (by rfl) (by rfl))⟩,
  ⟨29226, .support (SupportBatch52.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok40 (by rfl) (by rfl))⟩,
  ⟨29230, .support (SupportBatch52.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok40 (by rfl) (by rfl))⟩,
  ⟨29232, .support (SupportBatch52.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok41 (by rfl) (by rfl))⟩,
  ⟨29254, .support (SupportBatch52.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok41 (by rfl) (by rfl))⟩,
  ⟨29266, .support (SupportBatch52.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok41 (by rfl) (by rfl))⟩,
  ⟨29302, .support (SupportBatch52.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok42 (by rfl) (by rfl))⟩,
  ⟨29324, .support (SupportBatch52.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok43 (by rfl) (by rfl))⟩,
  ⟨29328, .support (SupportBatch52.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok43 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block185.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block185.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes185
