module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block280
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch58

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes280
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨16320, .support (SupportBatch58.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok35 (by rfl) (by rfl))⟩,
  ⟨16324, .support (SupportBatch58.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok35 (by rfl) (by rfl))⟩,
  ⟨16336, .support (SupportBatch58.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok35 (by rfl) (by rfl))⟩,
  ⟨16339, .support (SupportBatch58.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok35 (by rfl) (by rfl))⟩,
  ⟨16340, .support (SupportBatch58.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok36 (by rfl) (by rfl))⟩,
  ⟨16345, .support (SupportBatch58.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok36 (by rfl) (by rfl))⟩,
  ⟨16346, .support (SupportBatch58.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok36 (by rfl) (by rfl))⟩,
  ⟨16348, .support (SupportBatch58.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok36 (by rfl) (by rfl))⟩,
  ⟨16349, .support (SupportBatch58.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok37 (by rfl) (by rfl))⟩,
  ⟨16355, .support (SupportBatch58.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok37 (by rfl) (by rfl))⟩,
  ⟨16362, .support (SupportBatch58.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok37 (by rfl) (by rfl))⟩,
  ⟨16363, .support (SupportBatch58.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok37 (by rfl) (by rfl))⟩,
  ⟨16365, .support (SupportBatch58.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok38 (by rfl) (by rfl))⟩,
  ⟨16383, .support (SupportBatch58.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok38 (by rfl) (by rfl))⟩,
  ⟨16384, .support (SupportBatch58.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok38 (by rfl) (by rfl))⟩,
  ⟨16385, .support (SupportBatch58.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok39 (by rfl) (by rfl))⟩,
  ⟨16387, .support (SupportBatch58.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok39 (by rfl) (by rfl))⟩,
  ⟨16388, .support (SupportBatch58.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok39 (by rfl) (by rfl))⟩,
  ⟨16389, .support (SupportBatch58.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok39 (by rfl) (by rfl))⟩,
  ⟨16390, .support (SupportBatch58.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok40 (by rfl) (by rfl))⟩,
  ⟨16392, .support (SupportBatch58.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok40 (by rfl) (by rfl))⟩,
  ⟨16393, .support (SupportBatch58.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok40 (by rfl) (by rfl))⟩,
  ⟨16394, .support (SupportBatch58.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok40 (by rfl) (by rfl))⟩,
  ⟨16395, .support (SupportBatch58.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok41 (by rfl) (by rfl))⟩,
  ⟨16397, .support (SupportBatch58.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok41 (by rfl) (by rfl))⟩,
  ⟨16398, .support (SupportBatch58.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok41 (by rfl) (by rfl))⟩,
  ⟨16399, .support (SupportBatch58.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok41 (by rfl) (by rfl))⟩,
  ⟨16400, .support (SupportBatch58.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok42 (by rfl) (by rfl))⟩,
  ⟨16403, .support (SupportBatch58.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok42 (by rfl) (by rfl))⟩,
  ⟨16406, .support (SupportBatch58.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok42 (by rfl) (by rfl))⟩,
  ⟨16408, .support (SupportBatch58.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok43 (by rfl) (by rfl))⟩,
  ⟨16413, .support (SupportBatch58.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok43 (by rfl) (by rfl))⟩,
  ⟨16414, .support (SupportBatch58.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok43 (by rfl) (by rfl))⟩,
  ⟨16415, .support (SupportBatch58.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok43 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block280.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block280.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes280
