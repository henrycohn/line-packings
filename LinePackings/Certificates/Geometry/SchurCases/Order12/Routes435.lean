module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block435
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch85

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes435
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨25981, .support (SupportBatch85.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok32 (by rfl) (by rfl))⟩,
  ⟨25992, .support (SupportBatch85.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok32 (by rfl) (by rfl))⟩,
  ⟨25994, .support (SupportBatch85.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok33 (by rfl) (by rfl))⟩,
  ⟨25995, .support (SupportBatch85.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok33 (by rfl) (by rfl))⟩,
  ⟨25996, .support (SupportBatch85.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok33 (by rfl) (by rfl))⟩,
  ⟨25998, .support (SupportBatch85.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok33 (by rfl) (by rfl))⟩,
  ⟨26000, .support (SupportBatch85.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok34 (by rfl) (by rfl))⟩,
  ⟨26032, .support (SupportBatch85.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok35 (by rfl) (by rfl))⟩,
  ⟨26039, .support (SupportBatch85.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok35 (by rfl) (by rfl))⟩,
  ⟨26040, .support (SupportBatch85.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok35 (by rfl) (by rfl))⟩,
  ⟨26041, .support (SupportBatch85.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok36 (by rfl) (by rfl))⟩,
  ⟨26042, .support (SupportBatch85.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok36 (by rfl) (by rfl))⟩,
  ⟨26043, .support (SupportBatch85.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok36 (by rfl) (by rfl))⟩,
  ⟨26044, .support (SupportBatch85.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok36 (by rfl) (by rfl))⟩,
  ⟨26045, .support (SupportBatch85.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok37 (by rfl) (by rfl))⟩,
  ⟨26046, .support (SupportBatch85.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok37 (by rfl) (by rfl))⟩,
  ⟨26054, .support (SupportBatch85.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok38 (by rfl) (by rfl))⟩,
  ⟨26055, .support (SupportBatch85.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok38 (by rfl) (by rfl))⟩,
  ⟨26057, .support (SupportBatch85.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok39 (by rfl) (by rfl))⟩,
  ⟨26058, .support (SupportBatch85.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok39 (by rfl) (by rfl))⟩,
  ⟨26061, .support (SupportBatch85.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok39 (by rfl) (by rfl))⟩,
  ⟨26063, .support (SupportBatch85.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok39 (by rfl) (by rfl))⟩,
  ⟨26065, .support (SupportBatch85.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok40 (by rfl) (by rfl))⟩,
  ⟨26066, .support (SupportBatch85.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok40 (by rfl) (by rfl))⟩,
  ⟨26067, .support (SupportBatch85.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok40 (by rfl) (by rfl))⟩,
  ⟨26093, .support (SupportBatch85.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok44 (by rfl) (by rfl))⟩,
  ⟨26095, .support (SupportBatch85.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok44 (by rfl) (by rfl))⟩,
  ⟨26124, .support (SupportBatch85.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok47 (by rfl) (by rfl))⟩,
  ⟨26125, .support (SupportBatch85.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok48 (by rfl) (by rfl))⟩,
  ⟨26126, .support (SupportBatch85.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok48 (by rfl) (by rfl))⟩,
  ⟨26127, .support (SupportBatch85.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok48 (by rfl) (by rfl))⟩,
  ⟨26137, .support (SupportBatch85.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok49 (by rfl) (by rfl))⟩,
  ⟨26139, .support (SupportBatch85.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok49 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block435.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block435.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes435
