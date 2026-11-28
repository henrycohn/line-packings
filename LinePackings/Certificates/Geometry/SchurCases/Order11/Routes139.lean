module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block139
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch42

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes139
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨19134, .support (SupportBatch42.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok30 (by rfl) (by rfl))⟩,
  ⟨19140, .support (SupportBatch42.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok30 (by rfl) (by rfl))⟩,
  ⟨19146, .support (SupportBatch42.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok31 (by rfl) (by rfl))⟩,
  ⟨19148, .support (SupportBatch42.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok31 (by rfl) (by rfl))⟩,
  ⟨19152, .support (SupportBatch42.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok31 (by rfl) (by rfl))⟩,
  ⟨19154, .support (SupportBatch42.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok32 (by rfl) (by rfl))⟩,
  ⟨19162, .support (SupportBatch42.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok32 (by rfl) (by rfl))⟩,
  ⟨19163, .support (SupportBatch42.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok32 (by rfl) (by rfl))⟩,
  ⟨19165, .support (SupportBatch42.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok32 (by rfl) (by rfl))⟩,
  ⟨19168, .support (SupportBatch42.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok33 (by rfl) (by rfl))⟩,
  ⟨19169, .support (SupportBatch42.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok33 (by rfl) (by rfl))⟩,
  ⟨19173, .support (SupportBatch42.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok33 (by rfl) (by rfl))⟩,
  ⟨19174, .support (SupportBatch42.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok33 (by rfl) (by rfl))⟩,
  ⟨19179, .support (SupportBatch42.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok34 (by rfl) (by rfl))⟩,
  ⟨19183, .support (SupportBatch42.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok34 (by rfl) (by rfl))⟩,
  ⟨19187, .support (SupportBatch42.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok35 (by rfl) (by rfl))⟩,
  ⟨19194, .support (SupportBatch42.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok35 (by rfl) (by rfl))⟩,
  ⟨19196, .support (SupportBatch42.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok35 (by rfl) (by rfl))⟩,
  ⟨19197, .support (SupportBatch42.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok35 (by rfl) (by rfl))⟩,
  ⟨19198, .support (SupportBatch42.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok36 (by rfl) (by rfl))⟩,
  ⟨19203, .support (SupportBatch42.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok36 (by rfl) (by rfl))⟩,
  ⟨19218, .support (SupportBatch42.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok36 (by rfl) (by rfl))⟩,
  ⟨19222, .support (SupportBatch42.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok36 (by rfl) (by rfl))⟩,
  ⟨19228, .support (SupportBatch42.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok37 (by rfl) (by rfl))⟩,
  ⟨19229, .support (SupportBatch42.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok37 (by rfl) (by rfl))⟩,
  ⟨19232, .support (SupportBatch42.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok37 (by rfl) (by rfl))⟩,
  ⟨19234, .support (SupportBatch42.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok38 (by rfl) (by rfl))⟩,
  ⟨19236, .support (SupportBatch42.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok38 (by rfl) (by rfl))⟩,
  ⟨19240, .support (SupportBatch42.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok38 (by rfl) (by rfl))⟩,
  ⟨19244, .support (SupportBatch42.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok39 (by rfl) (by rfl))⟩,
  ⟨19248, .support (SupportBatch42.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok39 (by rfl) (by rfl))⟩,
  ⟨19253, .support (SupportBatch42.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok39 (by rfl) (by rfl))⟩,
  ⟨19254, .support (SupportBatch42.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok40 (by rfl) (by rfl))⟩,
  ⟨19255, .support (SupportBatch42.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok40 (by rfl) (by rfl))⟩,
  ⟨19259, .support (SupportBatch42.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok40 (by rfl) (by rfl))⟩,
  ⟨19262, .support (SupportBatch42.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok41 (by rfl) (by rfl))⟩,
  ⟨19264, .support (SupportBatch42.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok41 (by rfl) (by rfl))⟩,
  ⟨19266, .support (SupportBatch42.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok41 (by rfl) (by rfl))⟩,
  ⟨19270, .support (SupportBatch42.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok41 (by rfl) (by rfl))⟩,
  ⟨19272, .support (SupportBatch42.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok42 (by rfl) (by rfl))⟩,
  ⟨19274, .support (SupportBatch42.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok42 (by rfl) (by rfl))⟩,
  ⟨19276, .support (SupportBatch42.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok42 (by rfl) (by rfl))⟩,
  ⟨19278, .support (SupportBatch42.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok42 (by rfl) (by rfl))⟩,
  ⟨19279, .support (SupportBatch42.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok43 (by rfl) (by rfl))⟩,
  ⟨19283, .support (SupportBatch42.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok43 (by rfl) (by rfl))⟩,
  ⟨19287, .support (SupportBatch42.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok43 (by rfl) (by rfl))⟩,
  ⟨19292, .support (SupportBatch42.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok43 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block139.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block139.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes139
