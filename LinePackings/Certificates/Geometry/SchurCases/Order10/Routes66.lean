module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block66
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch7

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes66
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨5932, .support (SupportBatch7.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok25 (by rfl) (by rfl))⟩,
  ⟨5934, .support (SupportBatch7.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok25 (by rfl) (by rfl))⟩,
  ⟨5935, .support (SupportBatch7.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok26 (by rfl) (by rfl))⟩,
  ⟨5962, .support (SupportBatch7.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok26 (by rfl) (by rfl))⟩,
  ⟨5983, .support (SupportBatch7.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok26 (by rfl) (by rfl))⟩,
  ⟨5997, .support (SupportBatch7.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok26 (by rfl) (by rfl))⟩,
  ⟨6006, .support (SupportBatch7.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok27 (by rfl) (by rfl))⟩,
  ⟨6037, .support (SupportBatch7.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok27 (by rfl) (by rfl))⟩,
  ⟨6040, .support (SupportBatch7.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok27 (by rfl) (by rfl))⟩,
  ⟨6041, .support (SupportBatch7.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok27 (by rfl) (by rfl))⟩,
  ⟨6043, .support (SupportBatch7.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok28 (by rfl) (by rfl))⟩,
  ⟨6044, .support (SupportBatch7.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok28 (by rfl) (by rfl))⟩,
  ⟨6049, .support (SupportBatch7.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok28 (by rfl) (by rfl))⟩,
  ⟨6071, .support (SupportBatch7.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok28 (by rfl) (by rfl))⟩,
  ⟨6074, .support (SupportBatch7.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok29 (by rfl) (by rfl))⟩,
  ⟨6075, .support (SupportBatch7.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok29 (by rfl) (by rfl))⟩,
  ⟨6077, .support (SupportBatch7.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok29 (by rfl) (by rfl))⟩,
  ⟨6082, .support (SupportBatch7.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block66.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block66.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes66
