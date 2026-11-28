module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block199
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch56

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes199
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨34696, .support (SupportBatch56.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok12 (by rfl) (by rfl))⟩,
  ⟨34699, .support (SupportBatch56.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok12 (by rfl) (by rfl))⟩,
  ⟨34700, .support (SupportBatch56.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok12 (by rfl) (by rfl))⟩,
  ⟨34705, .support (SupportBatch56.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok13 (by rfl) (by rfl))⟩,
  ⟨34707, .support (SupportBatch56.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok13 (by rfl) (by rfl))⟩,
  ⟨34708, .support (SupportBatch56.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok13 (by rfl) (by rfl))⟩,
  ⟨34709, .support (SupportBatch56.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok13 (by rfl) (by rfl))⟩,
  ⟨34710, .support (SupportBatch56.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok14 (by rfl) (by rfl))⟩,
  ⟨34712, .support (SupportBatch56.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok14 (by rfl) (by rfl))⟩,
  ⟨34713, .support (SupportBatch56.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok14 (by rfl) (by rfl))⟩,
  ⟨34714, .support (SupportBatch56.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok14 (by rfl) (by rfl))⟩,
  ⟨34717, .support (SupportBatch56.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok15 (by rfl) (by rfl))⟩,
  ⟨34722, .support (SupportBatch56.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok15 (by rfl) (by rfl))⟩,
  ⟨34724, .support (SupportBatch56.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok15 (by rfl) (by rfl))⟩,
  ⟨34733, .support (SupportBatch56.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok15 (by rfl) (by rfl))⟩,
  ⟨34740, .support (SupportBatch56.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok16 (by rfl) (by rfl))⟩,
  ⟨34743, .support (SupportBatch56.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok16 (by rfl) (by rfl))⟩,
  ⟨34745, .support (SupportBatch56.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok16 (by rfl) (by rfl))⟩,
  ⟨34747, .support (SupportBatch56.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok16 (by rfl) (by rfl))⟩,
  ⟨34748, .support (SupportBatch56.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok17 (by rfl) (by rfl))⟩,
  ⟨34749, .support (SupportBatch56.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok17 (by rfl) (by rfl))⟩,
  ⟨34751, .support (SupportBatch56.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok17 (by rfl) (by rfl))⟩,
  ⟨34754, .support (SupportBatch56.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok18 (by rfl) (by rfl))⟩,
  ⟨34755, .support (SupportBatch56.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok18 (by rfl) (by rfl))⟩,
  ⟨34756, .support (SupportBatch56.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok18 (by rfl) (by rfl))⟩,
  ⟨34762, .support (SupportBatch56.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok19 (by rfl) (by rfl))⟩,
  ⟨34763, .support (SupportBatch56.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok19 (by rfl) (by rfl))⟩,
  ⟨34766, .support (SupportBatch56.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok19 (by rfl) (by rfl))⟩,
  ⟨34768, .support (SupportBatch56.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok20 (by rfl) (by rfl))⟩,
  ⟨34769, .support (SupportBatch56.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok20 (by rfl) (by rfl))⟩,
  ⟨34779, .support (SupportBatch56.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok20 (by rfl) (by rfl))⟩,
  ⟨34782, .support (SupportBatch56.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok20 (by rfl) (by rfl))⟩,
  ⟨34783, .support (SupportBatch56.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok21 (by rfl) (by rfl))⟩,
  ⟨34785, .support (SupportBatch56.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok21 (by rfl) (by rfl))⟩,
  ⟨34786, .support (SupportBatch56.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok21 (by rfl) (by rfl))⟩,
  ⟨34787, .support (SupportBatch56.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok21 (by rfl) (by rfl))⟩,
  ⟨34791, .support (SupportBatch56.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok22 (by rfl) (by rfl))⟩,
  ⟨34799, .support (SupportBatch56.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok22 (by rfl) (by rfl))⟩,
  ⟨34802, .support (SupportBatch56.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok22 (by rfl) (by rfl))⟩,
  ⟨34803, .support (SupportBatch56.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok23 (by rfl) (by rfl))⟩,
  ⟨34804, .support (SupportBatch56.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok23 (by rfl) (by rfl))⟩,
  ⟨34813, .support (SupportBatch56.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok23 (by rfl) (by rfl))⟩,
  ⟨34819, .support (SupportBatch56.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block199.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block199.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes199
