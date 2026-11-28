module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block47
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch16

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes47
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨8554, .support (SupportBatch16.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok22 (by rfl) (by rfl))⟩,
  ⟨8555, .support (SupportBatch16.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok22 (by rfl) (by rfl))⟩,
  ⟨8557, .support (SupportBatch16.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok22 (by rfl) (by rfl))⟩,
  ⟨8558, .support (SupportBatch16.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok23 (by rfl) (by rfl))⟩,
  ⟨8560, .support (SupportBatch16.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok23 (by rfl) (by rfl))⟩,
  ⟨8561, .support (SupportBatch16.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok23 (by rfl) (by rfl))⟩,
  ⟨8562, .support (SupportBatch16.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok23 (by rfl) (by rfl))⟩,
  ⟨8563, .support (SupportBatch16.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok24 (by rfl) (by rfl))⟩,
  ⟨8570, .support (SupportBatch16.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok24 (by rfl) (by rfl))⟩,
  ⟨8571, .support (SupportBatch16.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok24 (by rfl) (by rfl))⟩,
  ⟨8573, .support (SupportBatch16.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok24 (by rfl) (by rfl))⟩,
  ⟨8574, .support (SupportBatch16.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok25 (by rfl) (by rfl))⟩,
  ⟨8575, .support (SupportBatch16.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok25 (by rfl) (by rfl))⟩,
  ⟨8578, .support (SupportBatch16.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok25 (by rfl) (by rfl))⟩,
  ⟨8579, .support (SupportBatch16.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok25 (by rfl) (by rfl))⟩,
  ⟨8582, .support (SupportBatch16.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok26 (by rfl) (by rfl))⟩,
  ⟨8583, .support (SupportBatch16.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok26 (by rfl) (by rfl))⟩,
  ⟨8585, .support (SupportBatch16.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok26 (by rfl) (by rfl))⟩,
  ⟨8600, .support (SupportBatch16.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok26 (by rfl) (by rfl))⟩,
  ⟨8601, .support (SupportBatch16.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok27 (by rfl) (by rfl))⟩,
  ⟨8602, .support (SupportBatch16.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok27 (by rfl) (by rfl))⟩,
  ⟨8603, .support (SupportBatch16.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok27 (by rfl) (by rfl))⟩,
  ⟨8604, .support (SupportBatch16.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok27 (by rfl) (by rfl))⟩,
  ⟨8605, .support (SupportBatch16.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok28 (by rfl) (by rfl))⟩,
  ⟨8607, .support (SupportBatch16.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok28 (by rfl) (by rfl))⟩,
  ⟨8608, .support (SupportBatch16.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok28 (by rfl) (by rfl))⟩,
  ⟨8609, .support (SupportBatch16.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok28 (by rfl) (by rfl))⟩,
  ⟨8610, .support (SupportBatch16.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok29 (by rfl) (by rfl))⟩,
  ⟨8611, .support (SupportBatch16.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok29 (by rfl) (by rfl))⟩,
  ⟨8613, .support (SupportBatch16.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok29 (by rfl) (by rfl))⟩,
  ⟨8615, .support (SupportBatch16.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok29 (by rfl) (by rfl))⟩,
  ⟨8617, .support (SupportBatch16.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok30 (by rfl) (by rfl))⟩,
  ⟨8618, .support (SupportBatch16.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok30 (by rfl) (by rfl))⟩,
  ⟨8619, .support (SupportBatch16.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok30 (by rfl) (by rfl))⟩,
  ⟨8627, .support (SupportBatch16.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok30 (by rfl) (by rfl))⟩,
  ⟨8638, .support (SupportBatch16.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok31 (by rfl) (by rfl))⟩,
  ⟨8639, .support (SupportBatch16.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok31 (by rfl) (by rfl))⟩,
  ⟨8641, .support (SupportBatch16.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok31 (by rfl) (by rfl))⟩,
  ⟨8642, .support (SupportBatch16.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok31 (by rfl) (by rfl))⟩,
  ⟨8643, .support (SupportBatch16.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok32 (by rfl) (by rfl))⟩,
  ⟨8647, .support (SupportBatch16.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok32 (by rfl) (by rfl))⟩,
  ⟨8649, .support (SupportBatch16.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok32 (by rfl) (by rfl))⟩,
  ⟨8650, .support (SupportBatch16.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok32 (by rfl) (by rfl))⟩,
  ⟨8651, .support (SupportBatch16.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok33 (by rfl) (by rfl))⟩,
  ⟨8652, .support (SupportBatch16.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok33 (by rfl) (by rfl))⟩,
  ⟨8653, .support (SupportBatch16.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok33 (by rfl) (by rfl))⟩,
  ⟨8655, .support (SupportBatch16.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok33 (by rfl) (by rfl))⟩,
  ⟨8656, .support (SupportBatch16.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok34 (by rfl) (by rfl))⟩,
  ⟨8657, .support (SupportBatch16.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok34 (by rfl) (by rfl))⟩,
  ⟨8717, .support (SupportBatch16.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok34 (by rfl) (by rfl))⟩,
  ⟨8719, .support (SupportBatch16.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok34 (by rfl) (by rfl))⟩,
  ⟨8720, .support (SupportBatch16.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok35 (by rfl) (by rfl))⟩,
  ⟨8721, .support (SupportBatch16.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block47.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block47.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes47
