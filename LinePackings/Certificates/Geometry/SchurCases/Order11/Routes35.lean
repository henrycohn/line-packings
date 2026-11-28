module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block35
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch12

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes35
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨6168, .support (SupportBatch12.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok30 (by rfl) (by rfl))⟩,
  ⟨6173, .support (SupportBatch12.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok30 (by rfl) (by rfl))⟩,
  ⟨6175, .support (SupportBatch12.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok30 (by rfl) (by rfl))⟩,
  ⟨6176, .support (SupportBatch12.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok30 (by rfl) (by rfl))⟩,
  ⟨6178, .support (SupportBatch12.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok31 (by rfl) (by rfl))⟩,
  ⟨6179, .support (SupportBatch12.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok31 (by rfl) (by rfl))⟩,
  ⟨6180, .support (SupportBatch12.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok31 (by rfl) (by rfl))⟩,
  ⟨6184, .support (SupportBatch12.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok32 (by rfl) (by rfl))⟩,
  ⟨6186, .support (SupportBatch12.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok32 (by rfl) (by rfl))⟩,
  ⟨6187, .support (SupportBatch12.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok32 (by rfl) (by rfl))⟩,
  ⟨6194, .support (SupportBatch12.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok32 (by rfl) (by rfl))⟩,
  ⟨6196, .support (SupportBatch12.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok33 (by rfl) (by rfl))⟩,
  ⟨6202, .support (SupportBatch12.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok33 (by rfl) (by rfl))⟩,
  ⟨6205, .support (SupportBatch12.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok33 (by rfl) (by rfl))⟩,
  ⟨6206, .support (SupportBatch12.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok33 (by rfl) (by rfl))⟩,
  ⟨6207, .support (SupportBatch12.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok34 (by rfl) (by rfl))⟩,
  ⟨6208, .support (SupportBatch12.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok34 (by rfl) (by rfl))⟩,
  ⟨6209, .support (SupportBatch12.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok34 (by rfl) (by rfl))⟩,
  ⟨6211, .support (SupportBatch12.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok34 (by rfl) (by rfl))⟩,
  ⟨6212, .support (SupportBatch12.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok35 (by rfl) (by rfl))⟩,
  ⟨6213, .support (SupportBatch12.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok35 (by rfl) (by rfl))⟩,
  ⟨6214, .support (SupportBatch12.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok35 (by rfl) (by rfl))⟩,
  ⟨6218, .support (SupportBatch12.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok36 (by rfl) (by rfl))⟩,
  ⟨6219, .support (SupportBatch12.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok36 (by rfl) (by rfl))⟩,
  ⟨6221, .support (SupportBatch12.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok36 (by rfl) (by rfl))⟩,
  ⟨6222, .support (SupportBatch12.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok36 (by rfl) (by rfl))⟩,
  ⟨6224, .support (SupportBatch12.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok37 (by rfl) (by rfl))⟩,
  ⟨6258, .support (SupportBatch12.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok37 (by rfl) (by rfl))⟩,
  ⟨6265, .support (SupportBatch12.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok37 (by rfl) (by rfl))⟩,
  ⟨6267, .support (SupportBatch12.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok37 (by rfl) (by rfl))⟩,
  ⟨6445, .support (SupportBatch12.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok38 (by rfl) (by rfl))⟩,
  ⟨6447, .support (SupportBatch12.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok38 (by rfl) (by rfl))⟩,
  ⟨6449, .support (SupportBatch12.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok38 (by rfl) (by rfl))⟩,
  ⟨6450, .support (SupportBatch12.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok38 (by rfl) (by rfl))⟩,
  ⟨6454, .support (SupportBatch12.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok39 (by rfl) (by rfl))⟩,
  ⟨6460, .support (SupportBatch12.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok39 (by rfl) (by rfl))⟩,
  ⟨6463, .support (SupportBatch12.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok39 (by rfl) (by rfl))⟩,
  ⟨6465, .support (SupportBatch12.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok39 (by rfl) (by rfl))⟩,
  ⟨6467, .support (SupportBatch12.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok40 (by rfl) (by rfl))⟩,
  ⟨6468, .support (SupportBatch12.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok40 (by rfl) (by rfl))⟩,
  ⟨6478, .support (SupportBatch12.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok40 (by rfl) (by rfl))⟩,
  ⟨6488, .support (SupportBatch12.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok41 (by rfl) (by rfl))⟩,
  ⟨6495, .support (SupportBatch12.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok41 (by rfl) (by rfl))⟩,
  ⟨6528, .support (SupportBatch12.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok41 (by rfl) (by rfl))⟩,
  ⟨6532, .support (SupportBatch12.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok41 (by rfl) (by rfl))⟩,
  ⟨6533, .support (SupportBatch12.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok42 (by rfl) (by rfl))⟩,
  ⟨6534, .support (SupportBatch12.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok42 (by rfl) (by rfl))⟩,
  ⟨6541, .support (SupportBatch12.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok42 (by rfl) (by rfl))⟩,
  ⟨6542, .support (SupportBatch12.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok42 (by rfl) (by rfl))⟩,
  ⟨6544, .support (SupportBatch12.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok43 (by rfl) (by rfl))⟩,
  ⟨6546, .support (SupportBatch12.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok43 (by rfl) (by rfl))⟩,
  ⟨6552, .support (SupportBatch12.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok43 (by rfl) (by rfl))⟩,
  ⟨6553, .support (SupportBatch12.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok43 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block35.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block35.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes35
