module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block430
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch84

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes430
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨25491, .support (SupportBatch84.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok34 (by rfl) (by rfl))⟩,
  ⟨25492, .support (SupportBatch84.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok34 (by rfl) (by rfl))⟩,
  ⟨25493, .support (SupportBatch84.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok34 (by rfl) (by rfl))⟩,
  ⟨25509, .support (SupportBatch84.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok35 (by rfl) (by rfl))⟩,
  ⟨25511, .support (SupportBatch84.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok35 (by rfl) (by rfl))⟩,
  ⟨25513, .support (SupportBatch84.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok35 (by rfl) (by rfl))⟩,
  ⟨25515, .support (SupportBatch84.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok36 (by rfl) (by rfl))⟩,
  ⟨25517, .support (SupportBatch84.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok36 (by rfl) (by rfl))⟩,
  ⟨25518, .support (SupportBatch84.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok36 (by rfl) (by rfl))⟩,
  ⟨25521, .support (SupportBatch84.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok36 (by rfl) (by rfl))⟩,
  ⟨25524, .support (SupportBatch84.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok37 (by rfl) (by rfl))⟩,
  ⟨25525, .support (SupportBatch84.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok37 (by rfl) (by rfl))⟩,
  ⟨25526, .support (SupportBatch84.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok37 (by rfl) (by rfl))⟩,
  ⟨25527, .support (SupportBatch84.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok37 (by rfl) (by rfl))⟩,
  ⟨25539, .support (SupportBatch84.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok38 (by rfl) (by rfl))⟩,
  ⟨25543, .support (SupportBatch84.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok38 (by rfl) (by rfl))⟩,
  ⟨25544, .support (SupportBatch84.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok38 (by rfl) (by rfl))⟩,
  ⟨25546, .support (SupportBatch84.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok39 (by rfl) (by rfl))⟩,
  ⟨25548, .support (SupportBatch84.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok39 (by rfl) (by rfl))⟩,
  ⟨25556, .support (SupportBatch84.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok39 (by rfl) (by rfl))⟩,
  ⟨25566, .support (SupportBatch84.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok40 (by rfl) (by rfl))⟩,
  ⟨25582, .support (SupportBatch84.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok41 (by rfl) (by rfl))⟩,
  ⟨25588, .support (SupportBatch84.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok41 (by rfl) (by rfl))⟩,
  ⟨25592, .support (SupportBatch84.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok41 (by rfl) (by rfl))⟩,
  ⟨25597, .support (SupportBatch84.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok41 (by rfl) (by rfl))⟩,
  ⟨25612, .support (SupportBatch84.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok42 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block430.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block430.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes430
