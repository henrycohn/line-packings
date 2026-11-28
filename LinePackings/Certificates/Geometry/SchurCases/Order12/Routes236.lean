module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block236
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch49

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes236
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨13337, .support (SupportBatch49.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok33 (by rfl) (by rfl))⟩,
  ⟨13339, .support (SupportBatch49.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok34 (by rfl) (by rfl))⟩,
  ⟨13340, .support (SupportBatch49.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok34 (by rfl) (by rfl))⟩,
  ⟨13341, .support (SupportBatch49.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok34 (by rfl) (by rfl))⟩,
  ⟨13342, .support (SupportBatch49.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok34 (by rfl) (by rfl))⟩,
  ⟨13343, .support (SupportBatch49.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok35 (by rfl) (by rfl))⟩,
  ⟨13344, .support (SupportBatch49.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok35 (by rfl) (by rfl))⟩,
  ⟨13345, .support (SupportBatch49.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok35 (by rfl) (by rfl))⟩,
  ⟨13346, .support (SupportBatch49.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok35 (by rfl) (by rfl))⟩,
  ⟨13347, .support (SupportBatch49.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok36 (by rfl) (by rfl))⟩,
  ⟨13349, .support (SupportBatch49.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok36 (by rfl) (by rfl))⟩,
  ⟨13350, .support (SupportBatch49.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok36 (by rfl) (by rfl))⟩,
  ⟨13351, .support (SupportBatch49.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok36 (by rfl) (by rfl))⟩,
  ⟨13355, .support (SupportBatch49.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok37 (by rfl) (by rfl))⟩,
  ⟨13357, .support (SupportBatch49.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok37 (by rfl) (by rfl))⟩,
  ⟨13359, .support (SupportBatch49.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok37 (by rfl) (by rfl))⟩,
  ⟨13361, .support (SupportBatch49.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok37 (by rfl) (by rfl))⟩,
  ⟨13367, .support (SupportBatch49.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok38 (by rfl) (by rfl))⟩,
  ⟨13368, .support (SupportBatch49.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok38 (by rfl) (by rfl))⟩,
  ⟨13369, .support (SupportBatch49.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok38 (by rfl) (by rfl))⟩,
  ⟨13371, .support (SupportBatch49.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok38 (by rfl) (by rfl))⟩,
  ⟨13372, .support (SupportBatch49.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok39 (by rfl) (by rfl))⟩,
  ⟨13373, .support (SupportBatch49.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok39 (by rfl) (by rfl))⟩,
  ⟨13374, .support (SupportBatch49.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok39 (by rfl) (by rfl))⟩,
  ⟨13375, .support (SupportBatch49.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok39 (by rfl) (by rfl))⟩,
  ⟨13376, .support (SupportBatch49.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok40 (by rfl) (by rfl))⟩,
  ⟨13377, .support (SupportBatch49.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok40 (by rfl) (by rfl))⟩,
  ⟨13381, .support (SupportBatch49.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok40 (by rfl) (by rfl))⟩,
  ⟨13383, .support (SupportBatch49.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok40 (by rfl) (by rfl))⟩,
  ⟨13394, .support (SupportBatch49.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok41 (by rfl) (by rfl))⟩,
  ⟨13395, .support (SupportBatch49.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok41 (by rfl) (by rfl))⟩,
  ⟨13397, .support (SupportBatch49.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok41 (by rfl) (by rfl))⟩,
  ⟨13398, .support (SupportBatch49.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok41 (by rfl) (by rfl))⟩,
  ⟨13399, .support (SupportBatch49.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok42 (by rfl) (by rfl))⟩,
  ⟨13401, .support (SupportBatch49.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok42 (by rfl) (by rfl))⟩,
  ⟨13402, .support (SupportBatch49.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok42 (by rfl) (by rfl))⟩,
  ⟨13404, .support (SupportBatch49.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok42 (by rfl) (by rfl))⟩,
  ⟨13405, .support (SupportBatch49.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok43 (by rfl) (by rfl))⟩,
  ⟨13406, .support (SupportBatch49.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok43 (by rfl) (by rfl))⟩,
  ⟨13407, .support (SupportBatch49.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok43 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block236.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block236.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes236
