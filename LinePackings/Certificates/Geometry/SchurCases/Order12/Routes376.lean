module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block376
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch74

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes376
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨20831, .support (SupportBatch74.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok18 (by rfl) (by rfl))⟩,
  ⟨20832, .support (SupportBatch74.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok19 (by rfl) (by rfl))⟩,
  ⟨20833, .support (SupportBatch74.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok19 (by rfl) (by rfl))⟩,
  ⟨20835, .support (SupportBatch74.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok19 (by rfl) (by rfl))⟩,
  ⟨20836, .support (SupportBatch74.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok19 (by rfl) (by rfl))⟩,
  ⟨20837, .support (SupportBatch74.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok20 (by rfl) (by rfl))⟩,
  ⟨20838, .support (SupportBatch74.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok20 (by rfl) (by rfl))⟩,
  ⟨20839, .support (SupportBatch74.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok20 (by rfl) (by rfl))⟩,
  ⟨20843, .support (SupportBatch74.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok21 (by rfl) (by rfl))⟩,
  ⟨20844, .support (SupportBatch74.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok21 (by rfl) (by rfl))⟩,
  ⟨20845, .support (SupportBatch74.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok21 (by rfl) (by rfl))⟩,
  ⟨20846, .support (SupportBatch74.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok21 (by rfl) (by rfl))⟩,
  ⟨20850, .support (SupportBatch74.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok22 (by rfl) (by rfl))⟩,
  ⟨20859, .support (SupportBatch74.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok22 (by rfl) (by rfl))⟩,
  ⟨20862, .support (SupportBatch74.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok22 (by rfl) (by rfl))⟩,
  ⟨20883, .support (SupportBatch74.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok22 (by rfl) (by rfl))⟩,
  ⟨20888, .support (SupportBatch74.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok23 (by rfl) (by rfl))⟩,
  ⟨20897, .support (SupportBatch74.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok23 (by rfl) (by rfl))⟩,
  ⟨20900, .support (SupportBatch74.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok24 (by rfl) (by rfl))⟩,
  ⟨20905, .support (SupportBatch74.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok24 (by rfl) (by rfl))⟩,
  ⟨20906, .support (SupportBatch74.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok24 (by rfl) (by rfl))⟩,
  ⟨20909, .support (SupportBatch74.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok24 (by rfl) (by rfl))⟩,
  ⟨20912, .support (SupportBatch74.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok25 (by rfl) (by rfl))⟩,
  ⟨20921, .support (SupportBatch74.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok25 (by rfl) (by rfl))⟩,
  ⟨20923, .support (SupportBatch74.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok25 (by rfl) (by rfl))⟩,
  ⟨20925, .support (SupportBatch74.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok25 (by rfl) (by rfl))⟩,
  ⟨20928, .support (SupportBatch74.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok26 (by rfl) (by rfl))⟩,
  ⟨20929, .support (SupportBatch74.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok26 (by rfl) (by rfl))⟩,
  ⟨20931, .support (SupportBatch74.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok26 (by rfl) (by rfl))⟩,
  ⟨20932, .support (SupportBatch74.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok26 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block376.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block376.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes376
