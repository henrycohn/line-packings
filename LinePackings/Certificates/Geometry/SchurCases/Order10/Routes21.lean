module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block21
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch2

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes21
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨2022, .support (SupportBatch2.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok23 (by rfl) (by rfl))⟩,
  ⟨2023, .support (SupportBatch2.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok24 (by rfl) (by rfl))⟩,
  ⟨2025, .support (SupportBatch2.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok24 (by rfl) (by rfl))⟩,
  ⟨2026, .support (SupportBatch2.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok24 (by rfl) (by rfl))⟩,
  ⟨2027, .support (SupportBatch2.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok25 (by rfl) (by rfl))⟩,
  ⟨2029, .support (SupportBatch2.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok25 (by rfl) (by rfl))⟩,
  ⟨2030, .positive (stress1Chunk_sound StressBatch0.ok6 2030 (by decide))⟩,
  ⟨2031, .support (SupportBatch2.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok25 (by rfl) (by rfl))⟩,
  ⟨2032, .support (SupportBatch2.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok25 (by rfl) (by rfl))⟩,
  ⟨2033, .support (SupportBatch2.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok26 (by rfl) (by rfl))⟩,
  ⟨2035, .support (SupportBatch2.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok26 (by rfl) (by rfl))⟩,
  ⟨2041, .support (SupportBatch2.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok26 (by rfl) (by rfl))⟩,
  ⟨2045, .support (SupportBatch2.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok27 (by rfl) (by rfl))⟩,
  ⟨2049, .support (SupportBatch2.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok27 (by rfl) (by rfl))⟩,
  ⟨2051, .positive (stress1Chunk_sound StressBatch0.ok6 2051 (by decide))⟩,
  ⟨2052, .support (SupportBatch2.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok27 (by rfl) (by rfl))⟩,
  ⟨2053, .positive (stress1Chunk_sound StressBatch0.ok6 2053 (by decide))⟩,
  ⟨2054, .support (SupportBatch2.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok27 (by rfl) (by rfl))⟩,
  ⟨2055, .support (SupportBatch2.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok28 (by rfl) (by rfl))⟩,
  ⟨2057, .support (SupportBatch2.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok28 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block21.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block21.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes21
