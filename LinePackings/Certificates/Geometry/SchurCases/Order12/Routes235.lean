module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block235
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch49

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes235
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨13295, .support (SupportBatch49.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok25 (by rfl) (by rfl))⟩,
  ⟨13298, .support (SupportBatch49.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok25 (by rfl) (by rfl))⟩,
  ⟨13299, .support (SupportBatch49.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok26 (by rfl) (by rfl))⟩,
  ⟨13301, .support (SupportBatch49.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok26 (by rfl) (by rfl))⟩,
  ⟨13303, .support (SupportBatch49.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok26 (by rfl) (by rfl))⟩,
  ⟨13304, .support (SupportBatch49.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok27 (by rfl) (by rfl))⟩,
  ⟨13305, .support (SupportBatch49.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok27 (by rfl) (by rfl))⟩,
  ⟨13306, .support (SupportBatch49.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok27 (by rfl) (by rfl))⟩,
  ⟨13307, .support (SupportBatch49.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok27 (by rfl) (by rfl))⟩,
  ⟨13309, .support (SupportBatch49.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok28 (by rfl) (by rfl))⟩,
  ⟨13310, .support (SupportBatch49.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok28 (by rfl) (by rfl))⟩,
  ⟨13311, .support (SupportBatch49.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok28 (by rfl) (by rfl))⟩,
  ⟨13313, .support (SupportBatch49.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok28 (by rfl) (by rfl))⟩,
  ⟨13314, .support (SupportBatch49.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok29 (by rfl) (by rfl))⟩,
  ⟨13315, .support (SupportBatch49.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok29 (by rfl) (by rfl))⟩,
  ⟨13316, .support (SupportBatch49.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok29 (by rfl) (by rfl))⟩,
  ⟨13317, .support (SupportBatch49.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok29 (by rfl) (by rfl))⟩,
  ⟨13318, .support (SupportBatch49.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok30 (by rfl) (by rfl))⟩,
  ⟨13321, .support (SupportBatch49.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok30 (by rfl) (by rfl))⟩,
  ⟨13322, .support (SupportBatch49.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok30 (by rfl) (by rfl))⟩,
  ⟨13323, .support (SupportBatch49.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok30 (by rfl) (by rfl))⟩,
  ⟨13324, .support (SupportBatch49.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok31 (by rfl) (by rfl))⟩,
  ⟨13325, .support (SupportBatch49.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok31 (by rfl) (by rfl))⟩,
  ⟨13326, .support (SupportBatch49.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok31 (by rfl) (by rfl))⟩,
  ⟨13327, .support (SupportBatch49.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok31 (by rfl) (by rfl))⟩,
  ⟨13328, .support (SupportBatch49.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok32 (by rfl) (by rfl))⟩,
  ⟨13329, .support (SupportBatch49.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok32 (by rfl) (by rfl))⟩,
  ⟨13330, .support (SupportBatch49.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok32 (by rfl) (by rfl))⟩,
  ⟨13331, .support (SupportBatch49.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok32 (by rfl) (by rfl))⟩,
  ⟨13333, .support (SupportBatch49.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok33 (by rfl) (by rfl))⟩,
  ⟨13334, .support (SupportBatch49.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok33 (by rfl) (by rfl))⟩,
  ⟨13335, .support (SupportBatch49.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok33 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block235.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block235.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes235
