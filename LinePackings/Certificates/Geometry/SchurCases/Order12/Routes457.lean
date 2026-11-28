module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block457
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch90

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes457
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨27756, .support (SupportBatch90.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch90.ok10 (by rfl) (by rfl))⟩,
  ⟨27760, .support (SupportBatch90.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch90.ok11 (by rfl) (by rfl))⟩,
  ⟨27772, .support (SupportBatch90.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch90.ok12 (by rfl) (by rfl))⟩,
  ⟨27778, .support (SupportBatch90.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch90.ok13 (by rfl) (by rfl))⟩,
  ⟨27779, .support (SupportBatch90.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch90.ok13 (by rfl) (by rfl))⟩,
  ⟨27780, .support (SupportBatch90.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch90.ok14 (by rfl) (by rfl))⟩,
  ⟨27781, .support (SupportBatch90.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch90.ok14 (by rfl) (by rfl))⟩,
  ⟨27786, .support (SupportBatch90.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch90.ok15 (by rfl) (by rfl))⟩,
  ⟨27800, .support (SupportBatch90.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch90.ok17 (by rfl) (by rfl))⟩,
  ⟨27801, .support (SupportBatch90.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch90.ok17 (by rfl) (by rfl))⟩,
  ⟨27813, .support (SupportBatch90.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch90.ok18 (by rfl) (by rfl))⟩,
  ⟨27815, .support (SupportBatch90.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch90.ok18 (by rfl) (by rfl))⟩,
  ⟨27816, .support (SupportBatch90.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch90.ok19 (by rfl) (by rfl))⟩,
  ⟨27826, .support (SupportBatch90.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch90.ok20 (by rfl) (by rfl))⟩,
  ⟨27827, .support (SupportBatch90.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch90.ok20 (by rfl) (by rfl))⟩,
  ⟨27828, .support (SupportBatch90.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch90.ok20 (by rfl) (by rfl))⟩,
  ⟨27830, .support (SupportBatch90.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch90.ok20 (by rfl) (by rfl))⟩,
  ⟨27831, .support (SupportBatch90.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch90.ok21 (by rfl) (by rfl))⟩,
  ⟨27832, .support (SupportBatch90.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch90.ok21 (by rfl) (by rfl))⟩,
  ⟨27834, .support (SupportBatch90.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch90.ok21 (by rfl) (by rfl))⟩,
  ⟨27835, .support (SupportBatch90.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch90.ok21 (by rfl) (by rfl))⟩,
  ⟨27836, .support (SupportBatch90.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch90.ok22 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block457.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block457.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes457
