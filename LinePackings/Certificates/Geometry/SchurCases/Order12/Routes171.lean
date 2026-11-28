module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block171
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch37

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes171
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10387, .support (SupportBatch37.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok34 (by rfl) (by rfl))⟩,
  ⟨10389, .support (SupportBatch37.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok35 (by rfl) (by rfl))⟩,
  ⟨10390, .support (SupportBatch37.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok35 (by rfl) (by rfl))⟩,
  ⟨10391, .support (SupportBatch37.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok35 (by rfl) (by rfl))⟩,
  ⟨10392, .support (SupportBatch37.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok35 (by rfl) (by rfl))⟩,
  ⟨10393, .support (SupportBatch37.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok36 (by rfl) (by rfl))⟩,
  ⟨10394, .support (SupportBatch37.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok36 (by rfl) (by rfl))⟩,
  ⟨10396, .support (SupportBatch37.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok36 (by rfl) (by rfl))⟩,
  ⟨10397, .support (SupportBatch37.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok36 (by rfl) (by rfl))⟩,
  ⟨10398, .support (SupportBatch37.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok37 (by rfl) (by rfl))⟩,
  ⟨10399, .support (SupportBatch37.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok37 (by rfl) (by rfl))⟩,
  ⟨10400, .support (SupportBatch37.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok37 (by rfl) (by rfl))⟩,
  ⟨10401, .support (SupportBatch37.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok37 (by rfl) (by rfl))⟩,
  ⟨10402, .support (SupportBatch37.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok38 (by rfl) (by rfl))⟩,
  ⟨10403, .support (SupportBatch37.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok38 (by rfl) (by rfl))⟩,
  ⟨10404, .support (SupportBatch37.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok38 (by rfl) (by rfl))⟩,
  ⟨10405, .support (SupportBatch37.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok38 (by rfl) (by rfl))⟩,
  ⟨10409, .support (SupportBatch37.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok39 (by rfl) (by rfl))⟩,
  ⟨10410, .support (SupportBatch37.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok39 (by rfl) (by rfl))⟩,
  ⟨10413, .support (SupportBatch37.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok39 (by rfl) (by rfl))⟩,
  ⟨10414, .support (SupportBatch37.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok39 (by rfl) (by rfl))⟩,
  ⟨10415, .support (SupportBatch37.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok40 (by rfl) (by rfl))⟩,
  ⟨10416, .support (SupportBatch37.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok40 (by rfl) (by rfl))⟩,
  ⟨10418, .support (SupportBatch37.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok40 (by rfl) (by rfl))⟩,
  ⟨10419, .support (SupportBatch37.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok40 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block171.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block171.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes171
