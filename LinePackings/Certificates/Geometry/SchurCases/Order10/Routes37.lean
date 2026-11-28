module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block37
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch4

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes37
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨3096, .support (SupportBatch4.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok19 (by rfl) (by rfl))⟩,
  ⟨3125, .support (SupportBatch4.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok19 (by rfl) (by rfl))⟩,
  ⟨3127, .support (SupportBatch4.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok20 (by rfl) (by rfl))⟩,
  ⟨3145, .support (SupportBatch4.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok20 (by rfl) (by rfl))⟩,
  ⟨3147, .support (SupportBatch4.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok20 (by rfl) (by rfl))⟩,
  ⟨3149, .support (SupportBatch4.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok20 (by rfl) (by rfl))⟩,
  ⟨3153, .support (SupportBatch4.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok21 (by rfl) (by rfl))⟩,
  ⟨3155, .support (SupportBatch4.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok21 (by rfl) (by rfl))⟩,
  ⟨3159, .support (SupportBatch4.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok21 (by rfl) (by rfl))⟩,
  ⟨3173, .support (SupportBatch4.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok21 (by rfl) (by rfl))⟩,
  ⟨3180, .support (SupportBatch4.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok22 (by rfl) (by rfl))⟩,
  ⟨3182, .support (SupportBatch4.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok22 (by rfl) (by rfl))⟩,
  ⟨3191, .support (SupportBatch4.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok22 (by rfl) (by rfl))⟩,
  ⟨3193, .positive (stress1Chunk_sound StressBatch0.ok9 3193 (by decide))⟩,
  ⟨3194, .support (SupportBatch4.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok22 (by rfl) (by rfl))⟩,
  ⟨3195, .support (SupportBatch4.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok23 (by rfl) (by rfl))⟩,
  ⟨3200, .support (SupportBatch4.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok23 (by rfl) (by rfl))⟩,
  ⟨3204, .support (SupportBatch4.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok23 (by rfl) (by rfl))⟩,
  ⟨3208, .support (SupportBatch4.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok24 (by rfl) (by rfl))⟩,
  ⟨3211, .support (SupportBatch4.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok24 (by rfl) (by rfl))⟩,
  ⟨3215, .positive (stress1Chunk_sound StressBatch0.ok9 3215 (by decide))⟩,
  ⟨3216, .support (SupportBatch4.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok24 (by rfl) (by rfl))⟩,
  ⟨3217, .support (SupportBatch4.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok24 (by rfl) (by rfl))⟩,
  ⟨3218, .support (SupportBatch4.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok25 (by rfl) (by rfl))⟩,
  ⟨3221, .support (SupportBatch4.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok25 (by rfl) (by rfl))⟩,
  ⟨3224, .support (SupportBatch4.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok25 (by rfl) (by rfl))⟩,
  ⟨3240, .support (SupportBatch4.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok25 (by rfl) (by rfl))⟩,
  ⟨3242, .support (SupportBatch4.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok26 (by rfl) (by rfl))⟩,
  ⟨3253, .support (SupportBatch4.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok26 (by rfl) (by rfl))⟩,
  ⟨3255, .support (SupportBatch4.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok26 (by rfl) (by rfl))⟩,
  ⟨3268, .positive (stress1Chunk_sound StressBatch0.ok9 3268 (by decide))⟩]

theorem accepted : ∀ r ∈ Block37.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block37.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes37
