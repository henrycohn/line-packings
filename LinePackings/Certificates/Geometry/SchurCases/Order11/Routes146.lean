module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block146
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch44

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes146
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨20720, .support (SupportBatch44.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok20 (by rfl) (by rfl))⟩,
  ⟨20722, .support (SupportBatch44.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok20 (by rfl) (by rfl))⟩,
  ⟨20724, .support (SupportBatch44.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok20 (by rfl) (by rfl))⟩,
  ⟨20727, .support (SupportBatch44.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok20 (by rfl) (by rfl))⟩,
  ⟨20728, .support (SupportBatch44.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok21 (by rfl) (by rfl))⟩,
  ⟨20729, .support (SupportBatch44.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok21 (by rfl) (by rfl))⟩,
  ⟨20735, .support (SupportBatch44.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok21 (by rfl) (by rfl))⟩,
  ⟨20737, .support (SupportBatch44.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok21 (by rfl) (by rfl))⟩,
  ⟨20738, .support (SupportBatch44.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok22 (by rfl) (by rfl))⟩,
  ⟨20741, .support (SupportBatch44.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok22 (by rfl) (by rfl))⟩,
  ⟨20743, .support (SupportBatch44.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok22 (by rfl) (by rfl))⟩,
  ⟨20744, .support (SupportBatch44.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok22 (by rfl) (by rfl))⟩,
  ⟨20745, .support (SupportBatch44.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok23 (by rfl) (by rfl))⟩,
  ⟨20746, .support (SupportBatch44.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok23 (by rfl) (by rfl))⟩,
  ⟨20747, .support (SupportBatch44.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok23 (by rfl) (by rfl))⟩,
  ⟨20750, .support (SupportBatch44.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok23 (by rfl) (by rfl))⟩,
  ⟨20751, .support (SupportBatch44.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok24 (by rfl) (by rfl))⟩,
  ⟨20752, .support (SupportBatch44.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok24 (by rfl) (by rfl))⟩,
  ⟨20757, .support (SupportBatch44.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok25 (by rfl) (by rfl))⟩,
  ⟨20765, .support (SupportBatch44.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok25 (by rfl) (by rfl))⟩,
  ⟨20767, .support (SupportBatch44.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok25 (by rfl) (by rfl))⟩,
  ⟨20771, .support (SupportBatch44.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok26 (by rfl) (by rfl))⟩,
  ⟨20782, .support (SupportBatch44.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok26 (by rfl) (by rfl))⟩,
  ⟨20783, .support (SupportBatch44.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok26 (by rfl) (by rfl))⟩,
  ⟨20786, .support (SupportBatch44.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok26 (by rfl) (by rfl))⟩,
  ⟨20793, .support (SupportBatch44.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok27 (by rfl) (by rfl))⟩,
  ⟨20814, .support (SupportBatch44.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok27 (by rfl) (by rfl))⟩,
  ⟨20820, .support (SupportBatch44.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok27 (by rfl) (by rfl))⟩,
  ⟨20829, .support (SupportBatch44.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok28 (by rfl) (by rfl))⟩,
  ⟨20837, .support (SupportBatch44.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok28 (by rfl) (by rfl))⟩,
  ⟨20846, .support (SupportBatch44.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok29 (by rfl) (by rfl))⟩,
  ⟨20849, .support (SupportBatch44.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok29 (by rfl) (by rfl))⟩,
  ⟨20853, .support (SupportBatch44.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok30 (by rfl) (by rfl))⟩,
  ⟨20871, .support (SupportBatch44.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok30 (by rfl) (by rfl))⟩,
  ⟨20872, .support (SupportBatch44.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok30 (by rfl) (by rfl))⟩,
  ⟨20873, .support (SupportBatch44.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok30 (by rfl) (by rfl))⟩,
  ⟨20874, .support (SupportBatch44.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok31 (by rfl) (by rfl))⟩,
  ⟨20876, .support (SupportBatch44.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok31 (by rfl) (by rfl))⟩,
  ⟨20878, .support (SupportBatch44.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok31 (by rfl) (by rfl))⟩,
  ⟨20890, .support (SupportBatch44.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok32 (by rfl) (by rfl))⟩,
  ⟨20891, .support (SupportBatch44.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok32 (by rfl) (by rfl))⟩,
  ⟨20895, .support (SupportBatch44.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok32 (by rfl) (by rfl))⟩,
  ⟨20898, .support (SupportBatch44.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok32 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block146.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block146.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes146
