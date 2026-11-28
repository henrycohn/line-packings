module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block113
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch35

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes113
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨16382, .support (SupportBatch35.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok34 (by rfl) (by rfl))⟩,
  ⟨16383, .support (SupportBatch35.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok34 (by rfl) (by rfl))⟩,
  ⟨16384, .support (SupportBatch35.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok34 (by rfl) (by rfl))⟩,
  ⟨16385, .support (SupportBatch35.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok34 (by rfl) (by rfl))⟩,
  ⟨16386, .support (SupportBatch35.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok35 (by rfl) (by rfl))⟩,
  ⟨16387, .support (SupportBatch35.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok35 (by rfl) (by rfl))⟩,
  ⟨16389, .support (SupportBatch35.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok35 (by rfl) (by rfl))⟩,
  ⟨16390, .support (SupportBatch35.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok35 (by rfl) (by rfl))⟩,
  ⟨16391, .support (SupportBatch35.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok36 (by rfl) (by rfl))⟩,
  ⟨16392, .support (SupportBatch35.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok36 (by rfl) (by rfl))⟩,
  ⟨16393, .support (SupportBatch35.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok36 (by rfl) (by rfl))⟩,
  ⟨16394, .support (SupportBatch35.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok36 (by rfl) (by rfl))⟩,
  ⟨16395, .support (SupportBatch35.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok37 (by rfl) (by rfl))⟩,
  ⟨16396, .support (SupportBatch35.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok37 (by rfl) (by rfl))⟩,
  ⟨16398, .support (SupportBatch35.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok37 (by rfl) (by rfl))⟩,
  ⟨16399, .support (SupportBatch35.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok38 (by rfl) (by rfl))⟩,
  ⟨16400, .support (SupportBatch35.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok38 (by rfl) (by rfl))⟩,
  ⟨16401, .support (SupportBatch35.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok38 (by rfl) (by rfl))⟩,
  ⟨16402, .support (SupportBatch35.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok38 (by rfl) (by rfl))⟩,
  ⟨16403, .support (SupportBatch35.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok39 (by rfl) (by rfl))⟩,
  ⟨16404, .support (SupportBatch35.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok39 (by rfl) (by rfl))⟩,
  ⟨16405, .support (SupportBatch35.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok39 (by rfl) (by rfl))⟩,
  ⟨16406, .support (SupportBatch35.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok39 (by rfl) (by rfl))⟩,
  ⟨16407, .support (SupportBatch35.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok40 (by rfl) (by rfl))⟩,
  ⟨16408, .support (SupportBatch35.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok40 (by rfl) (by rfl))⟩,
  ⟨16409, .support (SupportBatch35.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok40 (by rfl) (by rfl))⟩,
  ⟨16411, .support (SupportBatch35.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok40 (by rfl) (by rfl))⟩,
  ⟨16414, .support (SupportBatch35.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok41 (by rfl) (by rfl))⟩,
  ⟨16415, .support (SupportBatch35.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok41 (by rfl) (by rfl))⟩,
  ⟨16416, .support (SupportBatch35.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok41 (by rfl) (by rfl))⟩,
  ⟨16417, .support (SupportBatch35.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok41 (by rfl) (by rfl))⟩,
  ⟨16419, .support (SupportBatch35.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok42 (by rfl) (by rfl))⟩,
  ⟨16420, .support (SupportBatch35.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok42 (by rfl) (by rfl))⟩,
  ⟨16421, .support (SupportBatch35.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok42 (by rfl) (by rfl))⟩,
  ⟨16424, .support (SupportBatch35.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok42 (by rfl) (by rfl))⟩,
  ⟨16427, .support (SupportBatch35.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok43 (by rfl) (by rfl))⟩,
  ⟨16433, .support (SupportBatch35.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok43 (by rfl) (by rfl))⟩,
  ⟨16434, .support (SupportBatch35.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok44 (by rfl) (by rfl))⟩,
  ⟨16437, .support (SupportBatch35.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok44 (by rfl) (by rfl))⟩,
  ⟨16439, .support (SupportBatch35.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok44 (by rfl) (by rfl))⟩,
  ⟨16440, .support (SupportBatch35.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok44 (by rfl) (by rfl))⟩,
  ⟨16442, .support (SupportBatch35.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok45 (by rfl) (by rfl))⟩,
  ⟨16443, .support (SupportBatch35.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok45 (by rfl) (by rfl))⟩,
  ⟨16444, .support (SupportBatch35.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok45 (by rfl) (by rfl))⟩,
  ⟨16447, .support (SupportBatch35.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok45 (by rfl) (by rfl))⟩,
  ⟨16448, .support (SupportBatch35.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok46 (by rfl) (by rfl))⟩,
  ⟨16449, .support (SupportBatch35.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok46 (by rfl) (by rfl))⟩,
  ⟨16450, .support (SupportBatch35.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok46 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block113.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block113.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes113
