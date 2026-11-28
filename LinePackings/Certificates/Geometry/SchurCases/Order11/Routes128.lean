module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block128
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch39

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes128
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨17521, .support (SupportBatch39.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok31 (by rfl) (by rfl))⟩,
  ⟨17524, .support (SupportBatch39.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok32 (by rfl) (by rfl))⟩,
  ⟨17525, .support (SupportBatch39.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok32 (by rfl) (by rfl))⟩,
  ⟨17526, .support (SupportBatch39.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok32 (by rfl) (by rfl))⟩,
  ⟨17527, .support (SupportBatch39.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok32 (by rfl) (by rfl))⟩,
  ⟨17528, .support (SupportBatch39.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok33 (by rfl) (by rfl))⟩,
  ⟨17529, .support (SupportBatch39.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok33 (by rfl) (by rfl))⟩,
  ⟨17530, .support (SupportBatch39.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok33 (by rfl) (by rfl))⟩,
  ⟨17535, .support (SupportBatch39.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok33 (by rfl) (by rfl))⟩,
  ⟨17538, .support (SupportBatch39.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok34 (by rfl) (by rfl))⟩,
  ⟨17539, .support (SupportBatch39.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok34 (by rfl) (by rfl))⟩,
  ⟨17541, .support (SupportBatch39.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok34 (by rfl) (by rfl))⟩,
  ⟨17542, .support (SupportBatch39.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok34 (by rfl) (by rfl))⟩,
  ⟨17543, .support (SupportBatch39.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok35 (by rfl) (by rfl))⟩,
  ⟨17544, .support (SupportBatch39.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok35 (by rfl) (by rfl))⟩,
  ⟨17545, .support (SupportBatch39.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok35 (by rfl) (by rfl))⟩,
  ⟨17546, .support (SupportBatch39.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok35 (by rfl) (by rfl))⟩,
  ⟨17547, .support (SupportBatch39.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok36 (by rfl) (by rfl))⟩,
  ⟨17548, .support (SupportBatch39.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok36 (by rfl) (by rfl))⟩,
  ⟨17550, .support (SupportBatch39.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok36 (by rfl) (by rfl))⟩,
  ⟨17553, .support (SupportBatch39.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok36 (by rfl) (by rfl))⟩,
  ⟨17555, .support (SupportBatch39.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok37 (by rfl) (by rfl))⟩,
  ⟨17558, .support (SupportBatch39.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok37 (by rfl) (by rfl))⟩,
  ⟨17559, .support (SupportBatch39.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok37 (by rfl) (by rfl))⟩,
  ⟨17560, .support (SupportBatch39.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok37 (by rfl) (by rfl))⟩,
  ⟨17561, .support (SupportBatch39.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok38 (by rfl) (by rfl))⟩,
  ⟨17564, .support (SupportBatch39.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok38 (by rfl) (by rfl))⟩,
  ⟨17565, .support (SupportBatch39.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok38 (by rfl) (by rfl))⟩,
  ⟨17567, .support (SupportBatch39.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok38 (by rfl) (by rfl))⟩,
  ⟨17570, .support (SupportBatch39.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok39 (by rfl) (by rfl))⟩,
  ⟨17571, .support (SupportBatch39.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok39 (by rfl) (by rfl))⟩,
  ⟨17578, .support (SupportBatch39.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok39 (by rfl) (by rfl))⟩,
  ⟨17580, .support (SupportBatch39.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok40 (by rfl) (by rfl))⟩,
  ⟨17581, .support (SupportBatch39.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok40 (by rfl) (by rfl))⟩,
  ⟨17582, .support (SupportBatch39.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok40 (by rfl) (by rfl))⟩,
  ⟨17584, .support (SupportBatch39.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok40 (by rfl) (by rfl))⟩,
  ⟨17585, .support (SupportBatch39.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok41 (by rfl) (by rfl))⟩,
  ⟨17586, .support (SupportBatch39.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok41 (by rfl) (by rfl))⟩,
  ⟨17587, .support (SupportBatch39.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok41 (by rfl) (by rfl))⟩,
  ⟨17588, .support (SupportBatch39.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok41 (by rfl) (by rfl))⟩,
  ⟨17589, .support (SupportBatch39.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok42 (by rfl) (by rfl))⟩,
  ⟨17590, .support (SupportBatch39.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok42 (by rfl) (by rfl))⟩,
  ⟨17591, .support (SupportBatch39.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok42 (by rfl) (by rfl))⟩,
  ⟨17592, .support (SupportBatch39.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok42 (by rfl) (by rfl))⟩,
  ⟨17593, .support (SupportBatch39.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok43 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block128.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block128.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes128
