module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block217
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch46

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes217
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12571, .support (SupportBatch46.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok31 (by rfl) (by rfl))⟩,
  ⟨12572, .support (SupportBatch46.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok31 (by rfl) (by rfl))⟩,
  ⟨12573, .support (SupportBatch46.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok31 (by rfl) (by rfl))⟩,
  ⟨12574, .support (SupportBatch46.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok31 (by rfl) (by rfl))⟩,
  ⟨12575, .support (SupportBatch46.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok32 (by rfl) (by rfl))⟩,
  ⟨12576, .support (SupportBatch46.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok32 (by rfl) (by rfl))⟩,
  ⟨12577, .support (SupportBatch46.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok32 (by rfl) (by rfl))⟩,
  ⟨12578, .support (SupportBatch46.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok32 (by rfl) (by rfl))⟩,
  ⟨12579, .support (SupportBatch46.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok33 (by rfl) (by rfl))⟩,
  ⟨12580, .support (SupportBatch46.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok33 (by rfl) (by rfl))⟩,
  ⟨12581, .support (SupportBatch46.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok33 (by rfl) (by rfl))⟩,
  ⟨12583, .support (SupportBatch46.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok34 (by rfl) (by rfl))⟩,
  ⟨12584, .support (SupportBatch46.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok34 (by rfl) (by rfl))⟩,
  ⟨12585, .support (SupportBatch46.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok34 (by rfl) (by rfl))⟩,
  ⟨12586, .support (SupportBatch46.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok34 (by rfl) (by rfl))⟩,
  ⟨12588, .support (SupportBatch46.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok35 (by rfl) (by rfl))⟩,
  ⟨12591, .support (SupportBatch46.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok35 (by rfl) (by rfl))⟩,
  ⟨12592, .support (SupportBatch46.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok35 (by rfl) (by rfl))⟩,
  ⟨12595, .support (SupportBatch46.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok36 (by rfl) (by rfl))⟩,
  ⟨12597, .support (SupportBatch46.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok36 (by rfl) (by rfl))⟩,
  ⟨12598, .support (SupportBatch46.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok36 (by rfl) (by rfl))⟩,
  ⟨12599, .support (SupportBatch46.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok36 (by rfl) (by rfl))⟩,
  ⟨12603, .support (SupportBatch46.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok37 (by rfl) (by rfl))⟩,
  ⟨12606, .support (SupportBatch46.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok37 (by rfl) (by rfl))⟩,
  ⟨12607, .support (SupportBatch46.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok37 (by rfl) (by rfl))⟩,
  ⟨12608, .support (SupportBatch46.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok37 (by rfl) (by rfl))⟩,
  ⟨12609, .support (SupportBatch46.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok38 (by rfl) (by rfl))⟩,
  ⟨12610, .support (SupportBatch46.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok38 (by rfl) (by rfl))⟩,
  ⟨12612, .support (SupportBatch46.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok38 (by rfl) (by rfl))⟩,
  ⟨12613, .support (SupportBatch46.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok38 (by rfl) (by rfl))⟩,
  ⟨12614, .support (SupportBatch46.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok39 (by rfl) (by rfl))⟩,
  ⟨12615, .support (SupportBatch46.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok39 (by rfl) (by rfl))⟩,
  ⟨12616, .support (SupportBatch46.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok39 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block217.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block217.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes217
