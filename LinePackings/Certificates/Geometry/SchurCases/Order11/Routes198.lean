module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block198
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch56

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes198
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨34570, .support (SupportBatch56.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok1 (by rfl) (by rfl))⟩,
  ⟨34571, .support (SupportBatch56.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok2 (by rfl) (by rfl))⟩,
  ⟨34573, .support (SupportBatch56.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok2 (by rfl) (by rfl))⟩,
  ⟨34575, .support (SupportBatch56.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok2 (by rfl) (by rfl))⟩,
  ⟨34576, .support (SupportBatch56.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok3 (by rfl) (by rfl))⟩,
  ⟨34587, .support (SupportBatch56.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok3 (by rfl) (by rfl))⟩,
  ⟨34591, .support (SupportBatch56.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok3 (by rfl) (by rfl))⟩,
  ⟨34622, .support (SupportBatch56.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok4 (by rfl) (by rfl))⟩,
  ⟨34626, .support (SupportBatch56.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok4 (by rfl) (by rfl))⟩,
  ⟨34632, .support (SupportBatch56.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok4 (by rfl) (by rfl))⟩,
  ⟨34636, .support (SupportBatch56.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok4 (by rfl) (by rfl))⟩,
  ⟨34647, .support (SupportBatch56.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok5 (by rfl) (by rfl))⟩,
  ⟨34654, .support (SupportBatch56.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok5 (by rfl) (by rfl))⟩,
  ⟨34655, .support (SupportBatch56.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok5 (by rfl) (by rfl))⟩,
  ⟨34656, .support (SupportBatch56.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok6 (by rfl) (by rfl))⟩,
  ⟨34657, .support (SupportBatch56.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok6 (by rfl) (by rfl))⟩,
  ⟨34658, .support (SupportBatch56.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok6 (by rfl) (by rfl))⟩,
  ⟨34659, .support (SupportBatch56.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok6 (by rfl) (by rfl))⟩,
  ⟨34661, .support (SupportBatch56.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok7 (by rfl) (by rfl))⟩,
  ⟨34664, .support (SupportBatch56.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok7 (by rfl) (by rfl))⟩,
  ⟨34665, .support (SupportBatch56.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok7 (by rfl) (by rfl))⟩,
  ⟨34667, .support (SupportBatch56.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok7 (by rfl) (by rfl))⟩,
  ⟨34668, .support (SupportBatch56.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok8 (by rfl) (by rfl))⟩,
  ⟨34669, .support (SupportBatch56.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok8 (by rfl) (by rfl))⟩,
  ⟨34670, .support (SupportBatch56.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok8 (by rfl) (by rfl))⟩,
  ⟨34671, .support (SupportBatch56.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok8 (by rfl) (by rfl))⟩,
  ⟨34674, .support (SupportBatch56.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok9 (by rfl) (by rfl))⟩,
  ⟨34678, .support (SupportBatch56.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok9 (by rfl) (by rfl))⟩,
  ⟨34679, .support (SupportBatch56.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok9 (by rfl) (by rfl))⟩,
  ⟨34680, .support (SupportBatch56.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok10 (by rfl) (by rfl))⟩,
  ⟨34681, .support (SupportBatch56.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok10 (by rfl) (by rfl))⟩,
  ⟨34682, .support (SupportBatch56.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok10 (by rfl) (by rfl))⟩,
  ⟨34687, .support (SupportBatch56.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok10 (by rfl) (by rfl))⟩,
  ⟨34690, .support (SupportBatch56.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok11 (by rfl) (by rfl))⟩,
  ⟨34692, .support (SupportBatch56.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok11 (by rfl) (by rfl))⟩,
  ⟨34693, .support (SupportBatch56.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok11 (by rfl) (by rfl))⟩,
  ⟨34694, .support (SupportBatch56.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok11 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block198.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block198.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes198
