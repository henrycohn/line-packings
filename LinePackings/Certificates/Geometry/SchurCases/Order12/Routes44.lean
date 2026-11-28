module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block44
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch11

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes44
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨3314, .support (SupportBatch11.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok34 (by rfl) (by rfl))⟩,
  ⟨3315, .support (SupportBatch11.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok34 (by rfl) (by rfl))⟩,
  ⟨3316, .support (SupportBatch11.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok34 (by rfl) (by rfl))⟩,
  ⟨3317, .support (SupportBatch11.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok34 (by rfl) (by rfl))⟩,
  ⟨3318, .support (SupportBatch11.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok35 (by rfl) (by rfl))⟩,
  ⟨3319, .support (SupportBatch11.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok35 (by rfl) (by rfl))⟩,
  ⟨3320, .support (SupportBatch11.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok35 (by rfl) (by rfl))⟩,
  ⟨3321, .support (SupportBatch11.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok35 (by rfl) (by rfl))⟩,
  ⟨3322, .support (SupportBatch11.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok36 (by rfl) (by rfl))⟩,
  ⟨3323, .support (SupportBatch11.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok36 (by rfl) (by rfl))⟩,
  ⟨3324, .support (SupportBatch11.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok36 (by rfl) (by rfl))⟩,
  ⟨3325, .support (SupportBatch11.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok36 (by rfl) (by rfl))⟩,
  ⟨3326, .support (SupportBatch11.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok37 (by rfl) (by rfl))⟩,
  ⟨3334, .support (SupportBatch11.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok37 (by rfl) (by rfl))⟩,
  ⟨3335, .support (SupportBatch11.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok37 (by rfl) (by rfl))⟩,
  ⟨3337, .support (SupportBatch11.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok37 (by rfl) (by rfl))⟩,
  ⟨3338, .support (SupportBatch11.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok38 (by rfl) (by rfl))⟩,
  ⟨3341, .support (SupportBatch11.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok38 (by rfl) (by rfl))⟩,
  ⟨3343, .support (SupportBatch11.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok38 (by rfl) (by rfl))⟩,
  ⟨3344, .support (SupportBatch11.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok38 (by rfl) (by rfl))⟩,
  ⟨3345, .support (SupportBatch11.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok39 (by rfl) (by rfl))⟩,
  ⟨3346, .support (SupportBatch11.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok39 (by rfl) (by rfl))⟩,
  ⟨3347, .support (SupportBatch11.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok39 (by rfl) (by rfl))⟩,
  ⟨3348, .support (SupportBatch11.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok39 (by rfl) (by rfl))⟩,
  ⟨3349, .support (SupportBatch11.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok40 (by rfl) (by rfl))⟩,
  ⟨3350, .support (SupportBatch11.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok40 (by rfl) (by rfl))⟩,
  ⟨3351, .support (SupportBatch11.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok40 (by rfl) (by rfl))⟩,
  ⟨3352, .support (SupportBatch11.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok40 (by rfl) (by rfl))⟩,
  ⟨3353, .support (SupportBatch11.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok41 (by rfl) (by rfl))⟩,
  ⟨3354, .support (SupportBatch11.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok41 (by rfl) (by rfl))⟩,
  ⟨3355, .support (SupportBatch11.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok41 (by rfl) (by rfl))⟩,
  ⟨3356, .support (SupportBatch11.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok41 (by rfl) (by rfl))⟩,
  ⟨3358, .support (SupportBatch11.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok42 (by rfl) (by rfl))⟩,
  ⟨3359, .support (SupportBatch11.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok42 (by rfl) (by rfl))⟩,
  ⟨3361, .support (SupportBatch11.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok42 (by rfl) (by rfl))⟩,
  ⟨3363, .support (SupportBatch11.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok42 (by rfl) (by rfl))⟩,
  ⟨3364, .support (SupportBatch11.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok43 (by rfl) (by rfl))⟩,
  ⟨3365, .support (SupportBatch11.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok43 (by rfl) (by rfl))⟩,
  ⟨3366, .support (SupportBatch11.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok43 (by rfl) (by rfl))⟩,
  ⟨3367, .support (SupportBatch11.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok43 (by rfl) (by rfl))⟩,
  ⟨3368, .support (SupportBatch11.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok44 (by rfl) (by rfl))⟩,
  ⟨3369, .support (SupportBatch11.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok44 (by rfl) (by rfl))⟩,
  ⟨3370, .support (SupportBatch11.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok44 (by rfl) (by rfl))⟩,
  ⟨3371, .support (SupportBatch11.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok44 (by rfl) (by rfl))⟩,
  ⟨3372, .support (SupportBatch11.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok45 (by rfl) (by rfl))⟩,
  ⟨3373, .support (SupportBatch11.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok45 (by rfl) (by rfl))⟩,
  ⟨3374, .support (SupportBatch11.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok45 (by rfl) (by rfl))⟩,
  ⟨3375, .support (SupportBatch11.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok45 (by rfl) (by rfl))⟩,
  ⟨3378, .support (SupportBatch11.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok46 (by rfl) (by rfl))⟩,
  ⟨3379, .support (SupportBatch11.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok46 (by rfl) (by rfl))⟩,
  ⟨3380, .support (SupportBatch11.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok46 (by rfl) (by rfl))⟩,
  ⟨3381, .support (SupportBatch11.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok46 (by rfl) (by rfl))⟩,
  ⟨3386, .support (SupportBatch11.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok47 (by rfl) (by rfl))⟩,
  ⟨3387, .support (SupportBatch11.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok47 (by rfl) (by rfl))⟩,
  ⟨3389, .support (SupportBatch11.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok47 (by rfl) (by rfl))⟩,
  ⟨3391, .support (SupportBatch11.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block44.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block44.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes44
