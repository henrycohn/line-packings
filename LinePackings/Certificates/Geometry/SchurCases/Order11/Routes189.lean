module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block189
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch53

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes189
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨30278, .support (SupportBatch53.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok21 (by rfl) (by rfl))⟩,
  ⟨30292, .support (SupportBatch53.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok21 (by rfl) (by rfl))⟩,
  ⟨30293, .support (SupportBatch53.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok21 (by rfl) (by rfl))⟩,
  ⟨30295, .support (SupportBatch53.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok22 (by rfl) (by rfl))⟩,
  ⟨30299, .support (SupportBatch53.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok22 (by rfl) (by rfl))⟩,
  ⟨30307, .support (SupportBatch53.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok22 (by rfl) (by rfl))⟩,
  ⟨30317, .support (SupportBatch53.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok22 (by rfl) (by rfl))⟩,
  ⟨30318, .support (SupportBatch53.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok23 (by rfl) (by rfl))⟩,
  ⟨30319, .support (SupportBatch53.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok23 (by rfl) (by rfl))⟩,
  ⟨30321, .support (SupportBatch53.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok23 (by rfl) (by rfl))⟩,
  ⟨30323, .support (SupportBatch53.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok23 (by rfl) (by rfl))⟩,
  ⟨30359, .support (SupportBatch53.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok26 (by rfl) (by rfl))⟩,
  ⟨30365, .support (SupportBatch53.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok26 (by rfl) (by rfl))⟩,
  ⟨30426, .support (SupportBatch53.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok27 (by rfl) (by rfl))⟩,
  ⟨30429, .support (SupportBatch53.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok27 (by rfl) (by rfl))⟩,
  ⟨30430, .support (SupportBatch53.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok27 (by rfl) (by rfl))⟩,
  ⟨30440, .support (SupportBatch53.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok27 (by rfl) (by rfl))⟩,
  ⟨30441, .support (SupportBatch53.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok28 (by rfl) (by rfl))⟩,
  ⟨30506, .support (SupportBatch53.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok28 (by rfl) (by rfl))⟩,
  ⟨30511, .support (SupportBatch53.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok29 (by rfl) (by rfl))⟩,
  ⟨30517, .support (SupportBatch53.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok29 (by rfl) (by rfl))⟩,
  ⟨30519, .support (SupportBatch53.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok29 (by rfl) (by rfl))⟩,
  ⟨30521, .support (SupportBatch53.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok29 (by rfl) (by rfl))⟩,
  ⟨30522, .support (SupportBatch53.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok30 (by rfl) (by rfl))⟩,
  ⟨30527, .support (SupportBatch53.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok30 (by rfl) (by rfl))⟩,
  ⟨30546, .support (SupportBatch53.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok31 (by rfl) (by rfl))⟩,
  ⟨30548, .support (SupportBatch53.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok31 (by rfl) (by rfl))⟩,
  ⟨30554, .support (SupportBatch53.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok31 (by rfl) (by rfl))⟩,
  ⟨30556, .support (SupportBatch53.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok32 (by rfl) (by rfl))⟩,
  ⟨30558, .support (SupportBatch53.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok32 (by rfl) (by rfl))⟩,
  ⟨30562, .support (SupportBatch53.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok32 (by rfl) (by rfl))⟩,
  ⟨30565, .support (SupportBatch53.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok32 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block189.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block189.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes189
