module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block38
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch4

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes38
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨3269, .support (SupportBatch4.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok26 (by rfl) (by rfl))⟩,
  ⟨3271, .support (SupportBatch4.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok27 (by rfl) (by rfl))⟩,
  ⟨3274, .support (SupportBatch4.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok27 (by rfl) (by rfl))⟩,
  ⟨3277, .positive (stress1Chunk_sound StressBatch0.ok9 3277 (by decide))⟩,
  ⟨3278, .support (SupportBatch4.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok27 (by rfl) (by rfl))⟩,
  ⟨3287, .support (SupportBatch4.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok28 (by rfl) (by rfl))⟩,
  ⟨3299, .support (SupportBatch4.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok28 (by rfl) (by rfl))⟩,
  ⟨3300, .support (SupportBatch4.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok28 (by rfl) (by rfl))⟩,
  ⟨3305, .support (SupportBatch4.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok29 (by rfl) (by rfl))⟩,
  ⟨3306, .positive (stress1Chunk_sound StressBatch0.ok9 3306 (by decide))⟩,
  ⟨3307, .support (SupportBatch4.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok29 (by rfl) (by rfl))⟩,
  ⟨3308, .support (SupportBatch4.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok29 (by rfl) (by rfl))⟩,
  ⟨3310, .support (SupportBatch4.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok29 (by rfl) (by rfl))⟩,
  ⟨3311, .support (SupportBatch4.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok30 (by rfl) (by rfl))⟩,
  ⟨3317, .support (SupportBatch4.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok30 (by rfl) (by rfl))⟩,
  ⟨3321, .support (SupportBatch4.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok30 (by rfl) (by rfl))⟩,
  ⟨3323, .support (SupportBatch4.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok30 (by rfl) (by rfl))⟩,
  ⟨3324, .support (SupportBatch4.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok31 (by rfl) (by rfl))⟩,
  ⟨3325, .support (SupportBatch4.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok31 (by rfl) (by rfl))⟩,
  ⟨3326, .support (SupportBatch4.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok31 (by rfl) (by rfl))⟩,
  ⟨3327, .support (SupportBatch4.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok31 (by rfl) (by rfl))⟩,
  ⟨3329, .support (SupportBatch4.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok32 (by rfl) (by rfl))⟩,
  ⟨3330, .support (SupportBatch4.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok32 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block38.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block38.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes38
