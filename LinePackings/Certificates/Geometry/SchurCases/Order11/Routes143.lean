module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block143
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch43

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes143
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨19747, .support (SupportBatch43.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok31 (by rfl) (by rfl))⟩,
  ⟨19748, .support (SupportBatch43.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok31 (by rfl) (by rfl))⟩,
  ⟨19749, .support (SupportBatch43.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok31 (by rfl) (by rfl))⟩,
  ⟨19750, .support (SupportBatch43.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok32 (by rfl) (by rfl))⟩,
  ⟨19752, .support (SupportBatch43.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok32 (by rfl) (by rfl))⟩,
  ⟨19755, .support (SupportBatch43.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok32 (by rfl) (by rfl))⟩,
  ⟨19756, .support (SupportBatch43.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok32 (by rfl) (by rfl))⟩,
  ⟨19766, .support (SupportBatch43.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok33 (by rfl) (by rfl))⟩,
  ⟨19768, .support (SupportBatch43.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok33 (by rfl) (by rfl))⟩,
  ⟨19769, .support (SupportBatch43.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok33 (by rfl) (by rfl))⟩,
  ⟨19775, .support (SupportBatch43.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok33 (by rfl) (by rfl))⟩,
  ⟨19778, .support (SupportBatch43.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok34 (by rfl) (by rfl))⟩,
  ⟨19780, .support (SupportBatch43.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok34 (by rfl) (by rfl))⟩,
  ⟨19781, .support (SupportBatch43.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok34 (by rfl) (by rfl))⟩,
  ⟨19782, .support (SupportBatch43.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok34 (by rfl) (by rfl))⟩,
  ⟨19783, .support (SupportBatch43.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok35 (by rfl) (by rfl))⟩,
  ⟨19784, .support (SupportBatch43.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok35 (by rfl) (by rfl))⟩,
  ⟨19790, .support (SupportBatch43.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok35 (by rfl) (by rfl))⟩,
  ⟨19792, .support (SupportBatch43.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok35 (by rfl) (by rfl))⟩,
  ⟨19794, .support (SupportBatch43.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok36 (by rfl) (by rfl))⟩,
  ⟨19796, .support (SupportBatch43.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok36 (by rfl) (by rfl))⟩,
  ⟨19797, .support (SupportBatch43.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok36 (by rfl) (by rfl))⟩,
  ⟨19798, .support (SupportBatch43.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok36 (by rfl) (by rfl))⟩,
  ⟨19800, .support (SupportBatch43.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok37 (by rfl) (by rfl))⟩,
  ⟨19802, .support (SupportBatch43.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok37 (by rfl) (by rfl))⟩,
  ⟨19809, .support (SupportBatch43.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok38 (by rfl) (by rfl))⟩,
  ⟨19810, .support (SupportBatch43.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok38 (by rfl) (by rfl))⟩,
  ⟨19811, .support (SupportBatch43.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok38 (by rfl) (by rfl))⟩,
  ⟨19812, .support (SupportBatch43.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok38 (by rfl) (by rfl))⟩,
  ⟨19813, .support (SupportBatch43.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok39 (by rfl) (by rfl))⟩,
  ⟨19817, .support (SupportBatch43.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok39 (by rfl) (by rfl))⟩,
  ⟨19821, .support (SupportBatch43.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok39 (by rfl) (by rfl))⟩,
  ⟨19822, .support (SupportBatch43.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok39 (by rfl) (by rfl))⟩,
  ⟨19823, .support (SupportBatch43.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok40 (by rfl) (by rfl))⟩,
  ⟨19824, .support (SupportBatch43.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok40 (by rfl) (by rfl))⟩,
  ⟨19826, .support (SupportBatch43.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok40 (by rfl) (by rfl))⟩,
  ⟨19827, .support (SupportBatch43.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok40 (by rfl) (by rfl))⟩,
  ⟨19828, .support (SupportBatch43.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok41 (by rfl) (by rfl))⟩,
  ⟨19830, .support (SupportBatch43.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok41 (by rfl) (by rfl))⟩,
  ⟨19831, .support (SupportBatch43.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok41 (by rfl) (by rfl))⟩,
  ⟨19832, .support (SupportBatch43.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok41 (by rfl) (by rfl))⟩,
  ⟨19837, .support (SupportBatch43.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok42 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block143.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block143.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes143
