module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block61
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch20

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes61
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨10607, .support (SupportBatch20.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok29 (by rfl) (by rfl))⟩,
  ⟨10608, .support (SupportBatch20.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok30 (by rfl) (by rfl))⟩,
  ⟨10609, .support (SupportBatch20.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok30 (by rfl) (by rfl))⟩,
  ⟨10610, .support (SupportBatch20.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok30 (by rfl) (by rfl))⟩,
  ⟨10611, .support (SupportBatch20.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok30 (by rfl) (by rfl))⟩,
  ⟨10612, .support (SupportBatch20.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok31 (by rfl) (by rfl))⟩,
  ⟨10613, .support (SupportBatch20.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok31 (by rfl) (by rfl))⟩,
  ⟨10614, .support (SupportBatch20.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok31 (by rfl) (by rfl))⟩,
  ⟨10615, .support (SupportBatch20.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok31 (by rfl) (by rfl))⟩,
  ⟨10616, .support (SupportBatch20.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok32 (by rfl) (by rfl))⟩,
  ⟨10617, .support (SupportBatch20.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok32 (by rfl) (by rfl))⟩,
  ⟨10618, .support (SupportBatch20.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok32 (by rfl) (by rfl))⟩,
  ⟨10619, .support (SupportBatch20.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok32 (by rfl) (by rfl))⟩,
  ⟨10621, .support (SupportBatch20.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok33 (by rfl) (by rfl))⟩,
  ⟨10624, .support (SupportBatch20.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok33 (by rfl) (by rfl))⟩,
  ⟨10626, .support (SupportBatch20.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok33 (by rfl) (by rfl))⟩,
  ⟨10627, .support (SupportBatch20.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok33 (by rfl) (by rfl))⟩,
  ⟨10628, .support (SupportBatch20.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok34 (by rfl) (by rfl))⟩,
  ⟨10629, .support (SupportBatch20.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok34 (by rfl) (by rfl))⟩,
  ⟨10630, .support (SupportBatch20.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok34 (by rfl) (by rfl))⟩,
  ⟨10631, .support (SupportBatch20.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok34 (by rfl) (by rfl))⟩,
  ⟨10632, .support (SupportBatch20.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok35 (by rfl) (by rfl))⟩,
  ⟨10633, .support (SupportBatch20.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok35 (by rfl) (by rfl))⟩,
  ⟨10634, .support (SupportBatch20.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok35 (by rfl) (by rfl))⟩,
  ⟨10636, .support (SupportBatch20.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok35 (by rfl) (by rfl))⟩,
  ⟨10637, .support (SupportBatch20.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok36 (by rfl) (by rfl))⟩,
  ⟨10638, .support (SupportBatch20.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok36 (by rfl) (by rfl))⟩,
  ⟨10639, .support (SupportBatch20.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok36 (by rfl) (by rfl))⟩,
  ⟨10641, .support (SupportBatch20.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok37 (by rfl) (by rfl))⟩,
  ⟨10642, .support (SupportBatch20.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok37 (by rfl) (by rfl))⟩,
  ⟨10643, .support (SupportBatch20.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok37 (by rfl) (by rfl))⟩,
  ⟨10644, .support (SupportBatch20.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok37 (by rfl) (by rfl))⟩,
  ⟨10645, .support (SupportBatch20.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok38 (by rfl) (by rfl))⟩,
  ⟨10646, .support (SupportBatch20.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok38 (by rfl) (by rfl))⟩,
  ⟨10647, .support (SupportBatch20.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok38 (by rfl) (by rfl))⟩,
  ⟨10648, .support (SupportBatch20.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok38 (by rfl) (by rfl))⟩,
  ⟨10649, .support (SupportBatch20.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok39 (by rfl) (by rfl))⟩,
  ⟨10651, .support (SupportBatch20.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok39 (by rfl) (by rfl))⟩,
  ⟨10652, .support (SupportBatch20.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok39 (by rfl) (by rfl))⟩,
  ⟨10653, .support (SupportBatch20.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok39 (by rfl) (by rfl))⟩,
  ⟨10654, .support (SupportBatch20.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok40 (by rfl) (by rfl))⟩,
  ⟨10656, .support (SupportBatch20.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok40 (by rfl) (by rfl))⟩,
  ⟨10657, .support (SupportBatch20.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok40 (by rfl) (by rfl))⟩,
  ⟨10659, .support (SupportBatch20.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok40 (by rfl) (by rfl))⟩,
  ⟨10660, .support (SupportBatch20.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok41 (by rfl) (by rfl))⟩,
  ⟨10662, .support (SupportBatch20.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok41 (by rfl) (by rfl))⟩,
  ⟨10663, .support (SupportBatch20.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok41 (by rfl) (by rfl))⟩,
  ⟨10664, .support (SupportBatch20.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok41 (by rfl) (by rfl))⟩,
  ⟨10665, .support (SupportBatch20.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok42 (by rfl) (by rfl))⟩,
  ⟨10667, .support (SupportBatch20.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok42 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block61.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block61.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes61
