module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block26
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch3

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes26
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨2397, .support (SupportBatch3.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok6 (by rfl) (by rfl))⟩,
  ⟨2398, .support (SupportBatch3.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok6 (by rfl) (by rfl))⟩,
  ⟨2400, .support (SupportBatch3.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok6 (by rfl) (by rfl))⟩,
  ⟨2403, .support (SupportBatch3.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok6 (by rfl) (by rfl))⟩,
  ⟨2404, .support (SupportBatch3.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok7 (by rfl) (by rfl))⟩,
  ⟨2405, .support (SupportBatch3.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok7 (by rfl) (by rfl))⟩,
  ⟨2407, .support (SupportBatch3.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok7 (by rfl) (by rfl))⟩,
  ⟨2408, .support (SupportBatch3.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok7 (by rfl) (by rfl))⟩,
  ⟨2410, .support (SupportBatch3.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok8 (by rfl) (by rfl))⟩,
  ⟨2411, .support (SupportBatch3.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok8 (by rfl) (by rfl))⟩,
  ⟨2416, .support (SupportBatch3.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok8 (by rfl) (by rfl))⟩,
  ⟨2420, .support (SupportBatch3.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok8 (by rfl) (by rfl))⟩,
  ⟨2422, .positive (stress1Chunk_sound StressBatch0.ok7 2422 (by decide))⟩,
  ⟨2423, .support (SupportBatch3.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok9 (by rfl) (by rfl))⟩,
  ⟨2424, .support (SupportBatch3.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok9 (by rfl) (by rfl))⟩,
  ⟨2426, .support (SupportBatch3.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok9 (by rfl) (by rfl))⟩,
  ⟨2430, .support (SupportBatch3.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok9 (by rfl) (by rfl))⟩,
  ⟨2434, .support (SupportBatch3.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok10 (by rfl) (by rfl))⟩,
  ⟨2435, .support (SupportBatch3.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok10 (by rfl) (by rfl))⟩,
  ⟨2439, .support (SupportBatch3.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block26.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block26.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes26
