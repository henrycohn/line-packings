module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block420
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch82

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes420
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨23726, .support (SupportBatch82.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok21 (by rfl) (by rfl))⟩,
  ⟨23728, .support (SupportBatch82.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok21 (by rfl) (by rfl))⟩,
  ⟨23729, .support (SupportBatch82.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok21 (by rfl) (by rfl))⟩,
  ⟨23730, .support (SupportBatch82.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok21 (by rfl) (by rfl))⟩,
  ⟨23732, .support (SupportBatch82.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok22 (by rfl) (by rfl))⟩,
  ⟨23733, .support (SupportBatch82.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok22 (by rfl) (by rfl))⟩,
  ⟨23734, .support (SupportBatch82.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok22 (by rfl) (by rfl))⟩,
  ⟨23740, .support (SupportBatch82.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok22 (by rfl) (by rfl))⟩,
  ⟨23742, .support (SupportBatch82.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok23 (by rfl) (by rfl))⟩,
  ⟨23748, .support (SupportBatch82.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok23 (by rfl) (by rfl))⟩,
  ⟨23750, .support (SupportBatch82.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok24 (by rfl) (by rfl))⟩,
  ⟨23752, .support (SupportBatch82.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok24 (by rfl) (by rfl))⟩,
  ⟨23754, .support (SupportBatch82.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok24 (by rfl) (by rfl))⟩,
  ⟨23764, .support (SupportBatch82.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok24 (by rfl) (by rfl))⟩,
  ⟨23765, .support (SupportBatch82.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok25 (by rfl) (by rfl))⟩,
  ⟨23772, .support (SupportBatch82.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok25 (by rfl) (by rfl))⟩,
  ⟨23796, .support (SupportBatch82.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok26 (by rfl) (by rfl))⟩,
  ⟨23802, .support (SupportBatch82.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok26 (by rfl) (by rfl))⟩,
  ⟨23811, .support (SupportBatch82.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok27 (by rfl) (by rfl))⟩,
  ⟨23818, .support (SupportBatch82.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok27 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block420.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block420.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes420
