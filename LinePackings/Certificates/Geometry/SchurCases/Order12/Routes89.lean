module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block89
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch21

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes89
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5942, .support (SupportBatch21.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok20 (by rfl) (by rfl))⟩,
  ⟨5944, .support (SupportBatch21.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok21 (by rfl) (by rfl))⟩,
  ⟨5945, .support (SupportBatch21.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok21 (by rfl) (by rfl))⟩,
  ⟨5946, .support (SupportBatch21.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok21 (by rfl) (by rfl))⟩,
  ⟨5947, .support (SupportBatch21.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok21 (by rfl) (by rfl))⟩,
  ⟨5948, .support (SupportBatch21.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok22 (by rfl) (by rfl))⟩,
  ⟨5949, .support (SupportBatch21.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok22 (by rfl) (by rfl))⟩,
  ⟨5950, .support (SupportBatch21.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok22 (by rfl) (by rfl))⟩,
  ⟨5951, .support (SupportBatch21.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok22 (by rfl) (by rfl))⟩,
  ⟨5952, .support (SupportBatch21.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok23 (by rfl) (by rfl))⟩,
  ⟨5953, .support (SupportBatch21.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok23 (by rfl) (by rfl))⟩,
  ⟨5954, .support (SupportBatch21.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok23 (by rfl) (by rfl))⟩,
  ⟨5955, .support (SupportBatch21.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok23 (by rfl) (by rfl))⟩,
  ⟨5956, .support (SupportBatch21.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok24 (by rfl) (by rfl))⟩,
  ⟨5957, .support (SupportBatch21.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok24 (by rfl) (by rfl))⟩,
  ⟨5958, .support (SupportBatch21.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok24 (by rfl) (by rfl))⟩,
  ⟨5959, .support (SupportBatch21.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok24 (by rfl) (by rfl))⟩,
  ⟨5960, .support (SupportBatch21.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok25 (by rfl) (by rfl))⟩,
  ⟨5961, .support (SupportBatch21.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok25 (by rfl) (by rfl))⟩,
  ⟨5962, .support (SupportBatch21.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok25 (by rfl) (by rfl))⟩,
  ⟨5963, .support (SupportBatch21.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok25 (by rfl) (by rfl))⟩,
  ⟨5964, .support (SupportBatch21.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok26 (by rfl) (by rfl))⟩,
  ⟨5965, .support (SupportBatch21.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok26 (by rfl) (by rfl))⟩,
  ⟨5966, .support (SupportBatch21.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok26 (by rfl) (by rfl))⟩,
  ⟨5967, .support (SupportBatch21.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok26 (by rfl) (by rfl))⟩,
  ⟨5968, .support (SupportBatch21.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok27 (by rfl) (by rfl))⟩,
  ⟨5969, .support (SupportBatch21.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok27 (by rfl) (by rfl))⟩,
  ⟨5970, .support (SupportBatch21.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok27 (by rfl) (by rfl))⟩,
  ⟨5971, .support (SupportBatch21.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok27 (by rfl) (by rfl))⟩,
  ⟨5973, .support (SupportBatch21.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok28 (by rfl) (by rfl))⟩,
  ⟨5977, .support (SupportBatch21.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok28 (by rfl) (by rfl))⟩,
  ⟨5978, .support (SupportBatch21.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok29 (by rfl) (by rfl))⟩,
  ⟨5980, .support (SupportBatch21.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok29 (by rfl) (by rfl))⟩,
  ⟨5982, .support (SupportBatch21.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block89.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block89.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes89
