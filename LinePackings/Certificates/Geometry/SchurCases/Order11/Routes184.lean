module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block184
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch52

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes184
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨28732, .support (SupportBatch52.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok23 (by rfl) (by rfl))⟩,
  ⟨28736, .support (SupportBatch52.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok23 (by rfl) (by rfl))⟩,
  ⟨28738, .support (SupportBatch52.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok23 (by rfl) (by rfl))⟩,
  ⟨28740, .support (SupportBatch52.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok23 (by rfl) (by rfl))⟩,
  ⟨28773, .support (SupportBatch52.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok24 (by rfl) (by rfl))⟩,
  ⟨28774, .support (SupportBatch52.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok24 (by rfl) (by rfl))⟩,
  ⟨28778, .support (SupportBatch52.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok24 (by rfl) (by rfl))⟩,
  ⟨28782, .support (SupportBatch52.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok24 (by rfl) (by rfl))⟩,
  ⟨28789, .support (SupportBatch52.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok25 (by rfl) (by rfl))⟩,
  ⟨28790, .support (SupportBatch52.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok25 (by rfl) (by rfl))⟩,
  ⟨28792, .support (SupportBatch52.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok25 (by rfl) (by rfl))⟩,
  ⟨28797, .support (SupportBatch52.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok25 (by rfl) (by rfl))⟩,
  ⟨28829, .support (SupportBatch52.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok26 (by rfl) (by rfl))⟩,
  ⟨28830, .support (SupportBatch52.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok26 (by rfl) (by rfl))⟩,
  ⟨28833, .support (SupportBatch52.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok26 (by rfl) (by rfl))⟩,
  ⟨28834, .support (SupportBatch52.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok27 (by rfl) (by rfl))⟩,
  ⟨28865, .support (SupportBatch52.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok27 (by rfl) (by rfl))⟩,
  ⟨28870, .support (SupportBatch52.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok27 (by rfl) (by rfl))⟩,
  ⟨28886, .support (SupportBatch52.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok27 (by rfl) (by rfl))⟩,
  ⟨28891, .support (SupportBatch52.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok28 (by rfl) (by rfl))⟩,
  ⟨28953, .support (SupportBatch52.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok28 (by rfl) (by rfl))⟩,
  ⟨28958, .support (SupportBatch52.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok28 (by rfl) (by rfl))⟩,
  ⟨28971, .support (SupportBatch52.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok29 (by rfl) (by rfl))⟩,
  ⟨29006, .support (SupportBatch52.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok29 (by rfl) (by rfl))⟩,
  ⟨29011, .support (SupportBatch52.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok29 (by rfl) (by rfl))⟩,
  ⟨29020, .support (SupportBatch52.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok29 (by rfl) (by rfl))⟩,
  ⟨29022, .support (SupportBatch52.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok30 (by rfl) (by rfl))⟩,
  ⟨29029, .support (SupportBatch52.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok30 (by rfl) (by rfl))⟩,
  ⟨29030, .support (SupportBatch52.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok30 (by rfl) (by rfl))⟩,
  ⟨29032, .support (SupportBatch52.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok30 (by rfl) (by rfl))⟩,
  ⟨29034, .support (SupportBatch52.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok31 (by rfl) (by rfl))⟩,
  ⟨29036, .support (SupportBatch52.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok31 (by rfl) (by rfl))⟩,
  ⟨29050, .support (SupportBatch52.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok31 (by rfl) (by rfl))⟩,
  ⟨29141, .support (SupportBatch52.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok31 (by rfl) (by rfl))⟩,
  ⟨29142, .support (SupportBatch52.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok32 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block184.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block184.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes184
