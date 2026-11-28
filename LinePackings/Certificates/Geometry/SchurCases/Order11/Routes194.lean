module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block194
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch54

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes194
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨32919, .support (SupportBatch54.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok31 (by rfl) (by rfl))⟩,
  ⟨32921, .support (SupportBatch54.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok31 (by rfl) (by rfl))⟩,
  ⟨32935, .support (SupportBatch54.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok32 (by rfl) (by rfl))⟩,
  ⟨32954, .support (SupportBatch54.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok32 (by rfl) (by rfl))⟩,
  ⟨32981, .support (SupportBatch54.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok33 (by rfl) (by rfl))⟩,
  ⟨32991, .support (SupportBatch54.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok33 (by rfl) (by rfl))⟩,
  ⟨33003, .support (SupportBatch54.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok33 (by rfl) (by rfl))⟩,
  ⟨33008, .support (SupportBatch54.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok34 (by rfl) (by rfl))⟩,
  ⟨33016, .support (SupportBatch54.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok34 (by rfl) (by rfl))⟩,
  ⟨33094, .support (SupportBatch54.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok34 (by rfl) (by rfl))⟩,
  ⟨33096, .support (SupportBatch54.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok34 (by rfl) (by rfl))⟩,
  ⟨33098, .support (SupportBatch54.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok35 (by rfl) (by rfl))⟩,
  ⟨33109, .support (SupportBatch54.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok35 (by rfl) (by rfl))⟩,
  ⟨33112, .support (SupportBatch54.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok35 (by rfl) (by rfl))⟩,
  ⟨33113, .support (SupportBatch54.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok36 (by rfl) (by rfl))⟩,
  ⟨33115, .support (SupportBatch54.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok36 (by rfl) (by rfl))⟩,
  ⟨33117, .support (SupportBatch54.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok36 (by rfl) (by rfl))⟩,
  ⟨33130, .support (SupportBatch54.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok37 (by rfl) (by rfl))⟩,
  ⟨33134, .support (SupportBatch54.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok37 (by rfl) (by rfl))⟩,
  ⟨33135, .support (SupportBatch54.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok37 (by rfl) (by rfl))⟩,
  ⟨33137, .support (SupportBatch54.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok37 (by rfl) (by rfl))⟩,
  ⟨33143, .support (SupportBatch54.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok38 (by rfl) (by rfl))⟩,
  ⟨33147, .support (SupportBatch54.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok38 (by rfl) (by rfl))⟩,
  ⟨33150, .support (SupportBatch54.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok38 (by rfl) (by rfl))⟩,
  ⟨33151, .support (SupportBatch54.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok39 (by rfl) (by rfl))⟩,
  ⟨33152, .support (SupportBatch54.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok39 (by rfl) (by rfl))⟩,
  ⟨33161, .support (SupportBatch54.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok39 (by rfl) (by rfl))⟩,
  ⟨33167, .support (SupportBatch54.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok39 (by rfl) (by rfl))⟩,
  ⟨33177, .support (SupportBatch54.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok40 (by rfl) (by rfl))⟩,
  ⟨33184, .support (SupportBatch54.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok40 (by rfl) (by rfl))⟩,
  ⟨33198, .support (SupportBatch54.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok41 (by rfl) (by rfl))⟩,
  ⟨33203, .support (SupportBatch54.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok41 (by rfl) (by rfl))⟩,
  ⟨33218, .support (SupportBatch54.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok41 (by rfl) (by rfl))⟩,
  ⟨33222, .support (SupportBatch54.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok42 (by rfl) (by rfl))⟩,
  ⟨33238, .support (SupportBatch54.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok43 (by rfl) (by rfl))⟩,
  ⟨33251, .support (SupportBatch54.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok43 (by rfl) (by rfl))⟩,
  ⟨33311, .support (SupportBatch54.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok43 (by rfl) (by rfl))⟩,
  ⟨33313, .support (SupportBatch54.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok43 (by rfl) (by rfl))⟩,
  ⟨33332, .support (SupportBatch54.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok44 (by rfl) (by rfl))⟩,
  ⟨33344, .support (SupportBatch54.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok44 (by rfl) (by rfl))⟩,
  ⟨33346, .support (SupportBatch54.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok44 (by rfl) (by rfl))⟩,
  ⟨33350, .support (SupportBatch54.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok44 (by rfl) (by rfl))⟩,
  ⟨33375, .support (SupportBatch54.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok45 (by rfl) (by rfl))⟩,
  ⟨33393, .support (SupportBatch54.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok45 (by rfl) (by rfl))⟩,
  ⟨33396, .support (SupportBatch54.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok45 (by rfl) (by rfl))⟩,
  ⟨33400, .support (SupportBatch54.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok45 (by rfl) (by rfl))⟩,
  ⟨33415, .support (SupportBatch54.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok46 (by rfl) (by rfl))⟩,
  ⟨33418, .support (SupportBatch54.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok46 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block194.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block194.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes194
