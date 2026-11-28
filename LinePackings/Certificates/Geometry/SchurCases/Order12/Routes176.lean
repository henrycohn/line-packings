module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block176
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch38

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes176
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10599, .support (SupportBatch38.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok30 (by rfl) (by rfl))⟩,
  ⟨10600, .support (SupportBatch38.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok31 (by rfl) (by rfl))⟩,
  ⟨10605, .support (SupportBatch38.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok31 (by rfl) (by rfl))⟩,
  ⟨10606, .support (SupportBatch38.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok31 (by rfl) (by rfl))⟩,
  ⟨10608, .support (SupportBatch38.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok31 (by rfl) (by rfl))⟩,
  ⟨10609, .support (SupportBatch38.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok32 (by rfl) (by rfl))⟩,
  ⟨10610, .support (SupportBatch38.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok32 (by rfl) (by rfl))⟩,
  ⟨10613, .support (SupportBatch38.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok32 (by rfl) (by rfl))⟩,
  ⟨10615, .support (SupportBatch38.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok33 (by rfl) (by rfl))⟩,
  ⟨10616, .support (SupportBatch38.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok33 (by rfl) (by rfl))⟩,
  ⟨10617, .support (SupportBatch38.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok33 (by rfl) (by rfl))⟩,
  ⟨10618, .support (SupportBatch38.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok34 (by rfl) (by rfl))⟩,
  ⟨10621, .support (SupportBatch38.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok34 (by rfl) (by rfl))⟩,
  ⟨10622, .support (SupportBatch38.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok34 (by rfl) (by rfl))⟩,
  ⟨10623, .support (SupportBatch38.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok34 (by rfl) (by rfl))⟩,
  ⟨10624, .support (SupportBatch38.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok35 (by rfl) (by rfl))⟩,
  ⟨10626, .support (SupportBatch38.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok35 (by rfl) (by rfl))⟩,
  ⟨10629, .support (SupportBatch38.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok36 (by rfl) (by rfl))⟩,
  ⟨10630, .support (SupportBatch38.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok36 (by rfl) (by rfl))⟩,
  ⟨10632, .support (SupportBatch38.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok36 (by rfl) (by rfl))⟩,
  ⟨10633, .support (SupportBatch38.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok36 (by rfl) (by rfl))⟩,
  ⟨10634, .support (SupportBatch38.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok37 (by rfl) (by rfl))⟩,
  ⟨10635, .support (SupportBatch38.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok37 (by rfl) (by rfl))⟩,
  ⟨10636, .support (SupportBatch38.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok37 (by rfl) (by rfl))⟩,
  ⟨10638, .support (SupportBatch38.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok38 (by rfl) (by rfl))⟩,
  ⟨10639, .support (SupportBatch38.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok38 (by rfl) (by rfl))⟩,
  ⟨10640, .support (SupportBatch38.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok38 (by rfl) (by rfl))⟩,
  ⟨10642, .support (SupportBatch38.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok38 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block176.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block176.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes176
