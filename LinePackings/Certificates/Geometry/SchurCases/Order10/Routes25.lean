module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block25
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch2
public import LinePackings.Certificates.Cases.Order10.SupportBatch3

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes25
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨2345, .support (SupportBatch2.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok49 (by rfl) (by rfl))⟩,
  ⟨2346, .positive (stress1Chunk_sound StressBatch0.ok7 2346 (by decide))⟩,
  ⟨2347, .support (SupportBatch2.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok49 (by rfl) (by rfl))⟩,
  ⟨2349, .positive (stress1Chunk_sound StressBatch0.ok7 2349 (by decide))⟩,
  ⟨2352, .support (SupportBatch2.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok49 (by rfl) (by rfl))⟩,
  ⟨2353, .support (SupportBatch3.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok0 (by rfl) (by rfl))⟩,
  ⟨2354, .support (SupportBatch3.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok0 (by rfl) (by rfl))⟩,
  ⟨2356, .support (SupportBatch3.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok0 (by rfl) (by rfl))⟩,
  ⟨2357, .support (SupportBatch3.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok0 (by rfl) (by rfl))⟩,
  ⟨2359, .positive (stress1Chunk_sound StressBatch0.ok7 2359 (by decide))⟩,
  ⟨2360, .support (SupportBatch3.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok1 (by rfl) (by rfl))⟩,
  ⟨2361, .support (SupportBatch3.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok1 (by rfl) (by rfl))⟩,
  ⟨2362, .positive (stress1Chunk_sound StressBatch0.ok7 2362 (by decide))⟩,
  ⟨2363, .support (SupportBatch3.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok1 (by rfl) (by rfl))⟩,
  ⟨2366, .support (SupportBatch3.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok1 (by rfl) (by rfl))⟩,
  ⟨2368, .support (SupportBatch3.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok2 (by rfl) (by rfl))⟩,
  ⟨2381, .support (SupportBatch3.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok3 (by rfl) (by rfl))⟩,
  ⟨2383, .support (SupportBatch3.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok3 (by rfl) (by rfl))⟩,
  ⟨2385, .support (SupportBatch3.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok4 (by rfl) (by rfl))⟩,
  ⟨2387, .support (SupportBatch3.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok4 (by rfl) (by rfl))⟩,
  ⟨2388, .support (SupportBatch3.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok4 (by rfl) (by rfl))⟩,
  ⟨2389, .support (SupportBatch3.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok4 (by rfl) (by rfl))⟩,
  ⟨2391, .support (SupportBatch3.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok5 (by rfl) (by rfl))⟩,
  ⟨2394, .support (SupportBatch3.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok5 (by rfl) (by rfl))⟩,
  ⟨2396, .support (SupportBatch3.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block25.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block25.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes25
