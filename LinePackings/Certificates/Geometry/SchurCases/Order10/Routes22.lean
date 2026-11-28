module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block22
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch2

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes22
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨2062, .support (SupportBatch2.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok28 (by rfl) (by rfl))⟩,
  ⟨2063, .support (SupportBatch2.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok28 (by rfl) (by rfl))⟩,
  ⟨2067, .support (SupportBatch2.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok29 (by rfl) (by rfl))⟩,
  ⟨2070, .support (SupportBatch2.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok29 (by rfl) (by rfl))⟩,
  ⟨2071, .support (SupportBatch2.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok29 (by rfl) (by rfl))⟩,
  ⟨2074, .support (SupportBatch2.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok30 (by rfl) (by rfl))⟩,
  ⟨2075, .support (SupportBatch2.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok30 (by rfl) (by rfl))⟩,
  ⟨2076, .support (SupportBatch2.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok30 (by rfl) (by rfl))⟩,
  ⟨2077, .support (SupportBatch2.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok30 (by rfl) (by rfl))⟩,
  ⟨2078, .support (SupportBatch2.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok31 (by rfl) (by rfl))⟩,
  ⟨2079, .support (SupportBatch2.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok31 (by rfl) (by rfl))⟩,
  ⟨2085, .support (SupportBatch2.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok31 (by rfl) (by rfl))⟩,
  ⟨2086, .support (SupportBatch2.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok32 (by rfl) (by rfl))⟩,
  ⟨2087, .support (SupportBatch2.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok32 (by rfl) (by rfl))⟩,
  ⟨2089, .support (SupportBatch2.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok32 (by rfl) (by rfl))⟩,
  ⟨2090, .positive (stress1Chunk_sound StressBatch0.ok6 2090 (by decide))⟩,
  ⟨2091, .positive (stress1Chunk_sound StressBatch0.ok6 2091 (by decide))⟩,
  ⟨2092, .support (SupportBatch2.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok32 (by rfl) (by rfl))⟩,
  ⟨2093, .positive (stress1Chunk_sound StressBatch0.ok6 2093 (by decide))⟩,
  ⟨2094, .support (SupportBatch2.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok33 (by rfl) (by rfl))⟩,
  ⟨2095, .support (SupportBatch2.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok33 (by rfl) (by rfl))⟩,
  ⟨2096, .support (SupportBatch2.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok33 (by rfl) (by rfl))⟩,
  ⟨2098, .support (SupportBatch2.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok33 (by rfl) (by rfl))⟩,
  ⟨2099, .support (SupportBatch2.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok34 (by rfl) (by rfl))⟩,
  ⟨2100, .support (SupportBatch2.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok34 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block22.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block22.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes22
