module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block14
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch5

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes14
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨3149, .support (SupportBatch5.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok32 (by rfl) (by rfl))⟩,
  ⟨3150, .support (SupportBatch5.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok32 (by rfl) (by rfl))⟩,
  ⟨3152, .support (SupportBatch5.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok32 (by rfl) (by rfl))⟩,
  ⟨3153, .support (SupportBatch5.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok32 (by rfl) (by rfl))⟩,
  ⟨3155, .support (SupportBatch5.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok33 (by rfl) (by rfl))⟩,
  ⟨3157, .support (SupportBatch5.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok33 (by rfl) (by rfl))⟩,
  ⟨3160, .support (SupportBatch5.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok33 (by rfl) (by rfl))⟩,
  ⟨3161, .support (SupportBatch5.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok33 (by rfl) (by rfl))⟩,
  ⟨3163, .support (SupportBatch5.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok34 (by rfl) (by rfl))⟩,
  ⟨3164, .support (SupportBatch5.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok34 (by rfl) (by rfl))⟩,
  ⟨3166, .support (SupportBatch5.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok34 (by rfl) (by rfl))⟩,
  ⟨3167, .support (SupportBatch5.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok34 (by rfl) (by rfl))⟩,
  ⟨3169, .support (SupportBatch5.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok35 (by rfl) (by rfl))⟩,
  ⟨3170, .support (SupportBatch5.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok35 (by rfl) (by rfl))⟩,
  ⟨3172, .support (SupportBatch5.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok35 (by rfl) (by rfl))⟩,
  ⟨3178, .support (SupportBatch5.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok35 (by rfl) (by rfl))⟩,
  ⟨3180, .support (SupportBatch5.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok36 (by rfl) (by rfl))⟩,
  ⟨3189, .support (SupportBatch5.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok36 (by rfl) (by rfl))⟩,
  ⟨3190, .support (SupportBatch5.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok36 (by rfl) (by rfl))⟩,
  ⟨3191, .support (SupportBatch5.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok36 (by rfl) (by rfl))⟩,
  ⟨3192, .support (SupportBatch5.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok37 (by rfl) (by rfl))⟩,
  ⟨3193, .support (SupportBatch5.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok37 (by rfl) (by rfl))⟩,
  ⟨3194, .support (SupportBatch5.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok37 (by rfl) (by rfl))⟩,
  ⟨3195, .support (SupportBatch5.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok37 (by rfl) (by rfl))⟩,
  ⟨3196, .support (SupportBatch5.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok38 (by rfl) (by rfl))⟩,
  ⟨3197, .support (SupportBatch5.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok38 (by rfl) (by rfl))⟩,
  ⟨3199, .support (SupportBatch5.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok38 (by rfl) (by rfl))⟩,
  ⟨3200, .support (SupportBatch5.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok38 (by rfl) (by rfl))⟩,
  ⟨3201, .support (SupportBatch5.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok39 (by rfl) (by rfl))⟩,
  ⟨3202, .support (SupportBatch5.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok39 (by rfl) (by rfl))⟩,
  ⟨3203, .support (SupportBatch5.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok39 (by rfl) (by rfl))⟩,
  ⟨3204, .support (SupportBatch5.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok39 (by rfl) (by rfl))⟩,
  ⟨3205, .support (SupportBatch5.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok40 (by rfl) (by rfl))⟩,
  ⟨3206, .support (SupportBatch5.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok40 (by rfl) (by rfl))⟩,
  ⟨3207, .support (SupportBatch5.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok40 (by rfl) (by rfl))⟩,
  ⟨3208, .support (SupportBatch5.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok40 (by rfl) (by rfl))⟩,
  ⟨3209, .support (SupportBatch5.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok41 (by rfl) (by rfl))⟩,
  ⟨3210, .support (SupportBatch5.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok41 (by rfl) (by rfl))⟩,
  ⟨3211, .support (SupportBatch5.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok41 (by rfl) (by rfl))⟩,
  ⟨3212, .support (SupportBatch5.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok41 (by rfl) (by rfl))⟩,
  ⟨3213, .support (SupportBatch5.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok42 (by rfl) (by rfl))⟩,
  ⟨3214, .support (SupportBatch5.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok42 (by rfl) (by rfl))⟩,
  ⟨3215, .support (SupportBatch5.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok42 (by rfl) (by rfl))⟩,
  ⟨3216, .support (SupportBatch5.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok42 (by rfl) (by rfl))⟩,
  ⟨3217, .support (SupportBatch5.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok43 (by rfl) (by rfl))⟩,
  ⟨3218, .support (SupportBatch5.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok43 (by rfl) (by rfl))⟩,
  ⟨3219, .support (SupportBatch5.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok43 (by rfl) (by rfl))⟩,
  ⟨3220, .support (SupportBatch5.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok43 (by rfl) (by rfl))⟩,
  ⟨3221, .support (SupportBatch5.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok44 (by rfl) (by rfl))⟩,
  ⟨3222, .support (SupportBatch5.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok44 (by rfl) (by rfl))⟩,
  ⟨3225, .support (SupportBatch5.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok44 (by rfl) (by rfl))⟩,
  ⟨3227, .support (SupportBatch5.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok44 (by rfl) (by rfl))⟩,
  ⟨3228, .support (SupportBatch5.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok45 (by rfl) (by rfl))⟩,
  ⟨3229, .support (SupportBatch5.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok45 (by rfl) (by rfl))⟩,
  ⟨3230, .support (SupportBatch5.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok45 (by rfl) (by rfl))⟩,
  ⟨3231, .support (SupportBatch5.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok45 (by rfl) (by rfl))⟩,
  ⟨3234, .support (SupportBatch5.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok46 (by rfl) (by rfl))⟩,
  ⟨3235, .support (SupportBatch5.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok46 (by rfl) (by rfl))⟩,
  ⟨3236, .support (SupportBatch5.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok46 (by rfl) (by rfl))⟩,
  ⟨3237, .support (SupportBatch5.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok46 (by rfl) (by rfl))⟩,
  ⟨3238, .support (SupportBatch5.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok47 (by rfl) (by rfl))⟩,
  ⟨3239, .support (SupportBatch5.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok47 (by rfl) (by rfl))⟩,
  ⟨3243, .support (SupportBatch5.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok47 (by rfl) (by rfl))⟩,
  ⟨3244, .support (SupportBatch5.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok47 (by rfl) (by rfl))⟩,
  ⟨3245, .support (SupportBatch5.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok48 (by rfl) (by rfl))⟩,
  ⟨3246, .support (SupportBatch5.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok48 (by rfl) (by rfl))⟩,
  ⟨3247, .support (SupportBatch5.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok48 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block14.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block14.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes14
