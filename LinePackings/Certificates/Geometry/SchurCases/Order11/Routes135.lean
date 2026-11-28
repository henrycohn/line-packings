module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block135
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch41

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes135
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨18447, .support (SupportBatch41.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok31 (by rfl) (by rfl))⟩,
  ⟨18457, .support (SupportBatch41.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok32 (by rfl) (by rfl))⟩,
  ⟨18458, .support (SupportBatch41.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok32 (by rfl) (by rfl))⟩,
  ⟨18460, .support (SupportBatch41.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok32 (by rfl) (by rfl))⟩,
  ⟨18462, .support (SupportBatch41.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok32 (by rfl) (by rfl))⟩,
  ⟨18463, .support (SupportBatch41.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok33 (by rfl) (by rfl))⟩,
  ⟨18465, .support (SupportBatch41.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok33 (by rfl) (by rfl))⟩,
  ⟨18466, .support (SupportBatch41.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok33 (by rfl) (by rfl))⟩,
  ⟨18468, .support (SupportBatch41.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok33 (by rfl) (by rfl))⟩,
  ⟨18473, .support (SupportBatch41.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok34 (by rfl) (by rfl))⟩,
  ⟨18474, .support (SupportBatch41.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok34 (by rfl) (by rfl))⟩,
  ⟨18475, .support (SupportBatch41.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok34 (by rfl) (by rfl))⟩,
  ⟨18503, .support (SupportBatch41.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok34 (by rfl) (by rfl))⟩,
  ⟨18504, .support (SupportBatch41.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok35 (by rfl) (by rfl))⟩,
  ⟨18507, .support (SupportBatch41.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok35 (by rfl) (by rfl))⟩,
  ⟨18533, .support (SupportBatch41.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok35 (by rfl) (by rfl))⟩,
  ⟨18538, .support (SupportBatch41.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok35 (by rfl) (by rfl))⟩,
  ⟨18543, .support (SupportBatch41.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok36 (by rfl) (by rfl))⟩,
  ⟨18547, .support (SupportBatch41.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok36 (by rfl) (by rfl))⟩,
  ⟨18549, .support (SupportBatch41.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok36 (by rfl) (by rfl))⟩,
  ⟨18614, .support (SupportBatch41.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok36 (by rfl) (by rfl))⟩,
  ⟨18617, .support (SupportBatch41.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok37 (by rfl) (by rfl))⟩,
  ⟨18621, .support (SupportBatch41.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok37 (by rfl) (by rfl))⟩,
  ⟨18623, .support (SupportBatch41.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok37 (by rfl) (by rfl))⟩,
  ⟨18624, .support (SupportBatch41.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok37 (by rfl) (by rfl))⟩,
  ⟨18629, .support (SupportBatch41.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok38 (by rfl) (by rfl))⟩,
  ⟨18631, .support (SupportBatch41.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok38 (by rfl) (by rfl))⟩,
  ⟨18635, .support (SupportBatch41.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok38 (by rfl) (by rfl))⟩,
  ⟨18636, .support (SupportBatch41.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok38 (by rfl) (by rfl))⟩,
  ⟨18637, .support (SupportBatch41.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok39 (by rfl) (by rfl))⟩,
  ⟨18645, .support (SupportBatch41.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok39 (by rfl) (by rfl))⟩,
  ⟨18647, .support (SupportBatch41.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok39 (by rfl) (by rfl))⟩,
  ⟨18652, .support (SupportBatch41.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok40 (by rfl) (by rfl))⟩,
  ⟨18655, .support (SupportBatch41.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok40 (by rfl) (by rfl))⟩,
  ⟨18657, .support (SupportBatch41.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok40 (by rfl) (by rfl))⟩,
  ⟨18658, .support (SupportBatch41.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok40 (by rfl) (by rfl))⟩,
  ⟨18662, .support (SupportBatch41.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok41 (by rfl) (by rfl))⟩,
  ⟨18671, .support (SupportBatch41.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok41 (by rfl) (by rfl))⟩,
  ⟨18672, .support (SupportBatch41.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok41 (by rfl) (by rfl))⟩,
  ⟨18673, .support (SupportBatch41.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok42 (by rfl) (by rfl))⟩,
  ⟨18675, .support (SupportBatch41.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok42 (by rfl) (by rfl))⟩,
  ⟨18676, .support (SupportBatch41.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok42 (by rfl) (by rfl))⟩,
  ⟨18679, .support (SupportBatch41.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok42 (by rfl) (by rfl))⟩,
  ⟨18680, .support (SupportBatch41.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok43 (by rfl) (by rfl))⟩,
  ⟨18681, .support (SupportBatch41.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok43 (by rfl) (by rfl))⟩,
  ⟨18682, .support (SupportBatch41.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok43 (by rfl) (by rfl))⟩,
  ⟨18687, .support (SupportBatch41.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok44 (by rfl) (by rfl))⟩,
  ⟨18688, .support (SupportBatch41.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok44 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block135.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block135.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes135
