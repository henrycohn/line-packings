module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block160
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch47

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes160
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨23525, .support (SupportBatch47.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok19 (by rfl) (by rfl))⟩,
  ⟨23526, .support (SupportBatch47.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok19 (by rfl) (by rfl))⟩,
  ⟨23527, .support (SupportBatch47.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok19 (by rfl) (by rfl))⟩,
  ⟨23528, .support (SupportBatch47.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok20 (by rfl) (by rfl))⟩,
  ⟨23530, .support (SupportBatch47.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok20 (by rfl) (by rfl))⟩,
  ⟨23531, .support (SupportBatch47.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok20 (by rfl) (by rfl))⟩,
  ⟨23532, .support (SupportBatch47.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok20 (by rfl) (by rfl))⟩,
  ⟨23534, .support (SupportBatch47.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok21 (by rfl) (by rfl))⟩,
  ⟨23558, .support (SupportBatch47.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok21 (by rfl) (by rfl))⟩,
  ⟨23561, .support (SupportBatch47.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok21 (by rfl) (by rfl))⟩,
  ⟨23566, .support (SupportBatch47.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok21 (by rfl) (by rfl))⟩,
  ⟨23568, .support (SupportBatch47.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok22 (by rfl) (by rfl))⟩,
  ⟨23569, .support (SupportBatch47.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok22 (by rfl) (by rfl))⟩,
  ⟨23572, .support (SupportBatch47.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok22 (by rfl) (by rfl))⟩,
  ⟨23575, .support (SupportBatch47.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok22 (by rfl) (by rfl))⟩,
  ⟨23578, .support (SupportBatch47.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok23 (by rfl) (by rfl))⟩,
  ⟨23580, .support (SupportBatch47.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok23 (by rfl) (by rfl))⟩,
  ⟨23582, .support (SupportBatch47.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok23 (by rfl) (by rfl))⟩,
  ⟨23584, .support (SupportBatch47.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok23 (by rfl) (by rfl))⟩,
  ⟨23587, .support (SupportBatch47.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok24 (by rfl) (by rfl))⟩,
  ⟨23588, .support (SupportBatch47.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok24 (by rfl) (by rfl))⟩,
  ⟨23590, .support (SupportBatch47.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok24 (by rfl) (by rfl))⟩,
  ⟨23591, .support (SupportBatch47.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok24 (by rfl) (by rfl))⟩,
  ⟨23592, .support (SupportBatch47.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok25 (by rfl) (by rfl))⟩,
  ⟨23594, .support (SupportBatch47.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok25 (by rfl) (by rfl))⟩,
  ⟨23597, .support (SupportBatch47.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok25 (by rfl) (by rfl))⟩,
  ⟨23598, .support (SupportBatch47.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok25 (by rfl) (by rfl))⟩,
  ⟨23603, .support (SupportBatch47.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok26 (by rfl) (by rfl))⟩,
  ⟨23604, .support (SupportBatch47.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok26 (by rfl) (by rfl))⟩,
  ⟨23605, .support (SupportBatch47.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok26 (by rfl) (by rfl))⟩,
  ⟨23606, .support (SupportBatch47.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok26 (by rfl) (by rfl))⟩,
  ⟨23607, .support (SupportBatch47.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok27 (by rfl) (by rfl))⟩,
  ⟨23609, .support (SupportBatch47.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok27 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block160.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block160.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes160
