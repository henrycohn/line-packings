module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block4
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch0

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes4
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨334, .support (SupportBatch0.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok25 (by rfl) (by rfl))⟩,
  ⟨335, .support (SupportBatch0.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok25 (by rfl) (by rfl))⟩,
  ⟨337, .positive (stress1Chunk_sound StressBatch0.ok2 337 (by decide))⟩,
  ⟨338, .support (SupportBatch0.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok25 (by rfl) (by rfl))⟩,
  ⟨341, .support (SupportBatch0.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok25 (by rfl) (by rfl))⟩,
  ⟨342, .support (SupportBatch0.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok26 (by rfl) (by rfl))⟩,
  ⟨344, .support (SupportBatch0.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok26 (by rfl) (by rfl))⟩,
  ⟨345, .support (SupportBatch0.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok26 (by rfl) (by rfl))⟩,
  ⟨346, .support (SupportBatch0.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok26 (by rfl) (by rfl))⟩,
  ⟨347, .support (SupportBatch0.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok27 (by rfl) (by rfl))⟩,
  ⟨349, .positive (stress1Chunk_sound StressBatch0.ok2 349 (by decide))⟩,
  ⟨350, .support (SupportBatch0.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok27 (by rfl) (by rfl))⟩,
  ⟨351, .support (SupportBatch0.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok27 (by rfl) (by rfl))⟩,
  ⟨352, .positive (stress1Chunk_sound StressBatch0.ok2 352 (by decide))⟩,
  ⟨353, .support (SupportBatch0.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok27 (by rfl) (by rfl))⟩,
  ⟨354, .support (SupportBatch0.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok28 (by rfl) (by rfl))⟩,
  ⟨356, .support (SupportBatch0.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok28 (by rfl) (by rfl))⟩,
  ⟨357, .support (SupportBatch0.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok28 (by rfl) (by rfl))⟩,
  ⟨359, .support (SupportBatch0.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok29 (by rfl) (by rfl))⟩,
  ⟨360, .support (SupportBatch0.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok29 (by rfl) (by rfl))⟩,
  ⟨361, .support (SupportBatch0.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok29 (by rfl) (by rfl))⟩,
  ⟨362, .support (SupportBatch0.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block4.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block4.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes4
