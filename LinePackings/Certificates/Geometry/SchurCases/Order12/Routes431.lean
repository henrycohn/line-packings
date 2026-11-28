module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block431
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch84
public import LinePackings.Certificates.Cases.Order12.SupportBatch85

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes431
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨25614, .support (SupportBatch84.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok42 (by rfl) (by rfl))⟩,
  ⟨25615, .support (SupportBatch84.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok42 (by rfl) (by rfl))⟩,
  ⟨25616, .support (SupportBatch84.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok42 (by rfl) (by rfl))⟩,
  ⟨25621, .support (SupportBatch84.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok43 (by rfl) (by rfl))⟩,
  ⟨25628, .support (SupportBatch84.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok43 (by rfl) (by rfl))⟩,
  ⟨25630, .support (SupportBatch84.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok43 (by rfl) (by rfl))⟩,
  ⟨25634, .support (SupportBatch84.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok43 (by rfl) (by rfl))⟩,
  ⟨25638, .support (SupportBatch84.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok44 (by rfl) (by rfl))⟩,
  ⟨25640, .support (SupportBatch84.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok44 (by rfl) (by rfl))⟩,
  ⟨25641, .support (SupportBatch84.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok44 (by rfl) (by rfl))⟩,
  ⟨25642, .support (SupportBatch84.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok44 (by rfl) (by rfl))⟩,
  ⟨25643, .support (SupportBatch84.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok45 (by rfl) (by rfl))⟩,
  ⟨25649, .support (SupportBatch84.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok45 (by rfl) (by rfl))⟩,
  ⟨25653, .support (SupportBatch84.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok46 (by rfl) (by rfl))⟩,
  ⟨25654, .support (SupportBatch84.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok46 (by rfl) (by rfl))⟩,
  ⟨25655, .support (SupportBatch84.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok47 (by rfl) (by rfl))⟩,
  ⟨25657, .support (SupportBatch84.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok47 (by rfl) (by rfl))⟩,
  ⟨25662, .support (SupportBatch84.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok47 (by rfl) (by rfl))⟩,
  ⟨25663, .support (SupportBatch84.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok47 (by rfl) (by rfl))⟩,
  ⟨25665, .support (SupportBatch84.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok48 (by rfl) (by rfl))⟩,
  ⟨25667, .support (SupportBatch84.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok48 (by rfl) (by rfl))⟩,
  ⟨25668, .support (SupportBatch84.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok48 (by rfl) (by rfl))⟩,
  ⟨25678, .support (SupportBatch84.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok49 (by rfl) (by rfl))⟩,
  ⟨25679, .support (SupportBatch85.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok0 (by rfl) (by rfl))⟩,
  ⟨25680, .support (SupportBatch85.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok0 (by rfl) (by rfl))⟩,
  ⟨25681, .support (SupportBatch85.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok0 (by rfl) (by rfl))⟩,
  ⟨25683, .support (SupportBatch85.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok0 (by rfl) (by rfl))⟩,
  ⟨25684, .support (SupportBatch85.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok1 (by rfl) (by rfl))⟩,
  ⟨25685, .support (SupportBatch85.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok1 (by rfl) (by rfl))⟩,
  ⟨25686, .support (SupportBatch85.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok1 (by rfl) (by rfl))⟩,
  ⟨25687, .support (SupportBatch85.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok1 (by rfl) (by rfl))⟩,
  ⟨25688, .support (SupportBatch85.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok2 (by rfl) (by rfl))⟩,
  ⟨25690, .support (SupportBatch85.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok2 (by rfl) (by rfl))⟩,
  ⟨25693, .support (SupportBatch85.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok3 (by rfl) (by rfl))⟩,
  ⟨25695, .support (SupportBatch85.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok3 (by rfl) (by rfl))⟩,
  ⟨25702, .support (SupportBatch85.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok4 (by rfl) (by rfl))⟩,
  ⟨25703, .support (SupportBatch85.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok4 (by rfl) (by rfl))⟩,
  ⟨25704, .support (SupportBatch85.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok4 (by rfl) (by rfl))⟩,
  ⟨25706, .support (SupportBatch85.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok5 (by rfl) (by rfl))⟩,
  ⟨25711, .support (SupportBatch85.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block431.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block431.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes431
