module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block26
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes26
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨4382, .support (SupportBatch9.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok34 (by rfl) (by rfl))⟩,
  ⟨4383, .support (SupportBatch9.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok34 (by rfl) (by rfl))⟩,
  ⟨4384, .support (SupportBatch9.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok34 (by rfl) (by rfl))⟩,
  ⟨4385, .support (SupportBatch9.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok35 (by rfl) (by rfl))⟩,
  ⟨4386, .support (SupportBatch9.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok35 (by rfl) (by rfl))⟩,
  ⟨4387, .support (SupportBatch9.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok35 (by rfl) (by rfl))⟩,
  ⟨4388, .support (SupportBatch9.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok35 (by rfl) (by rfl))⟩,
  ⟨4389, .support (SupportBatch9.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok36 (by rfl) (by rfl))⟩,
  ⟨4391, .support (SupportBatch9.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok36 (by rfl) (by rfl))⟩,
  ⟨4392, .support (SupportBatch9.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok36 (by rfl) (by rfl))⟩,
  ⟨4393, .support (SupportBatch9.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok36 (by rfl) (by rfl))⟩,
  ⟨4394, .support (SupportBatch9.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok37 (by rfl) (by rfl))⟩,
  ⟨4395, .support (SupportBatch9.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok37 (by rfl) (by rfl))⟩,
  ⟨4396, .support (SupportBatch9.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok37 (by rfl) (by rfl))⟩,
  ⟨4397, .support (SupportBatch9.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok37 (by rfl) (by rfl))⟩,
  ⟨4398, .support (SupportBatch9.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok38 (by rfl) (by rfl))⟩,
  ⟨4399, .support (SupportBatch9.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok38 (by rfl) (by rfl))⟩,
  ⟨4401, .support (SupportBatch9.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok38 (by rfl) (by rfl))⟩,
  ⟨4403, .support (SupportBatch9.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok38 (by rfl) (by rfl))⟩,
  ⟨4404, .support (SupportBatch9.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok39 (by rfl) (by rfl))⟩,
  ⟨4407, .support (SupportBatch9.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok39 (by rfl) (by rfl))⟩,
  ⟨4408, .support (SupportBatch9.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok39 (by rfl) (by rfl))⟩,
  ⟨4409, .support (SupportBatch9.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok39 (by rfl) (by rfl))⟩,
  ⟨4410, .support (SupportBatch9.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok40 (by rfl) (by rfl))⟩,
  ⟨4411, .support (SupportBatch9.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok40 (by rfl) (by rfl))⟩,
  ⟨4412, .support (SupportBatch9.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok40 (by rfl) (by rfl))⟩,
  ⟨4413, .support (SupportBatch9.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok40 (by rfl) (by rfl))⟩,
  ⟨4414, .support (SupportBatch9.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok41 (by rfl) (by rfl))⟩,
  ⟨4415, .support (SupportBatch9.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok41 (by rfl) (by rfl))⟩,
  ⟨4416, .support (SupportBatch9.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok41 (by rfl) (by rfl))⟩,
  ⟨4417, .support (SupportBatch9.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok41 (by rfl) (by rfl))⟩,
  ⟨4418, .support (SupportBatch9.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok42 (by rfl) (by rfl))⟩,
  ⟨4419, .support (SupportBatch9.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok42 (by rfl) (by rfl))⟩,
  ⟨4420, .support (SupportBatch9.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok42 (by rfl) (by rfl))⟩,
  ⟨4421, .support (SupportBatch9.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok42 (by rfl) (by rfl))⟩,
  ⟨4424, .support (SupportBatch9.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok43 (by rfl) (by rfl))⟩,
  ⟨4425, .support (SupportBatch9.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok43 (by rfl) (by rfl))⟩,
  ⟨4426, .support (SupportBatch9.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok43 (by rfl) (by rfl))⟩,
  ⟨4427, .support (SupportBatch9.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok44 (by rfl) (by rfl))⟩,
  ⟨4428, .support (SupportBatch9.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok44 (by rfl) (by rfl))⟩,
  ⟨4429, .support (SupportBatch9.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok44 (by rfl) (by rfl))⟩,
  ⟨4430, .support (SupportBatch9.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok44 (by rfl) (by rfl))⟩,
  ⟨4431, .support (SupportBatch9.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok45 (by rfl) (by rfl))⟩,
  ⟨4435, .support (SupportBatch9.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok45 (by rfl) (by rfl))⟩,
  ⟨4436, .support (SupportBatch9.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok45 (by rfl) (by rfl))⟩,
  ⟨4437, .support (SupportBatch9.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok45 (by rfl) (by rfl))⟩,
  ⟨4438, .support (SupportBatch9.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok46 (by rfl) (by rfl))⟩,
  ⟨4439, .support (SupportBatch9.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok46 (by rfl) (by rfl))⟩,
  ⟨4440, .support (SupportBatch9.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok46 (by rfl) (by rfl))⟩,
  ⟨4441, .support (SupportBatch9.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok46 (by rfl) (by rfl))⟩,
  ⟨4442, .support (SupportBatch9.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok47 (by rfl) (by rfl))⟩,
  ⟨4443, .support (SupportBatch9.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok47 (by rfl) (by rfl))⟩,
  ⟨4444, .support (SupportBatch9.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok47 (by rfl) (by rfl))⟩,
  ⟨4445, .support (SupportBatch9.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block26.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block26.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes26
