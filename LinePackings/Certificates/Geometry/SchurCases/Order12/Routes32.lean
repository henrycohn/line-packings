module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block32
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch8

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes32
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨2430, .support (SupportBatch8.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok28 (by rfl) (by rfl))⟩,
  ⟨2431, .support (SupportBatch8.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok28 (by rfl) (by rfl))⟩,
  ⟨2432, .support (SupportBatch8.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok29 (by rfl) (by rfl))⟩,
  ⟨2433, .support (SupportBatch8.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok29 (by rfl) (by rfl))⟩,
  ⟨2435, .support (SupportBatch8.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok29 (by rfl) (by rfl))⟩,
  ⟨2436, .support (SupportBatch8.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok29 (by rfl) (by rfl))⟩,
  ⟨2437, .support (SupportBatch8.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok30 (by rfl) (by rfl))⟩,
  ⟨2438, .support (SupportBatch8.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok30 (by rfl) (by rfl))⟩,
  ⟨2439, .support (SupportBatch8.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok30 (by rfl) (by rfl))⟩,
  ⟨2441, .support (SupportBatch8.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok31 (by rfl) (by rfl))⟩,
  ⟨2442, .support (SupportBatch8.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok31 (by rfl) (by rfl))⟩,
  ⟨2443, .positive (stress1Chunk_sound StressBatch0.ok14 2443 (by decide))⟩,
  ⟨2444, .positive (stress1Chunk_sound StressBatch0.ok14 2444 (by decide))⟩,
  ⟨2445, .support (SupportBatch8.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok31 (by rfl) (by rfl))⟩,
  ⟨2446, .positive (stress1Chunk_sound StressBatch1.ok0 2446 (by decide))⟩,
  ⟨2447, .support (SupportBatch8.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok31 (by rfl) (by rfl))⟩,
  ⟨2448, .support (SupportBatch8.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok32 (by rfl) (by rfl))⟩,
  ⟨2449, .support (SupportBatch8.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok32 (by rfl) (by rfl))⟩,
  ⟨2450, .support (SupportBatch8.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok32 (by rfl) (by rfl))⟩,
  ⟨2451, .positive (stress1Chunk_sound StressBatch1.ok0 2451 (by decide))⟩,
  ⟨2452, .support (SupportBatch8.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok32 (by rfl) (by rfl))⟩,
  ⟨2453, .support (SupportBatch8.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok33 (by rfl) (by rfl))⟩,
  ⟨2454, .support (SupportBatch8.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok33 (by rfl) (by rfl))⟩,
  ⟨2455, .support (SupportBatch8.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok33 (by rfl) (by rfl))⟩,
  ⟨2456, .support (SupportBatch8.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok33 (by rfl) (by rfl))⟩,
  ⟨2457, .support (SupportBatch8.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok34 (by rfl) (by rfl))⟩,
  ⟨2458, .support (SupportBatch8.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok34 (by rfl) (by rfl))⟩,
  ⟨2459, .support (SupportBatch8.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok34 (by rfl) (by rfl))⟩,
  ⟨2460, .support (SupportBatch8.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok34 (by rfl) (by rfl))⟩,
  ⟨2461, .support (SupportBatch8.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok35 (by rfl) (by rfl))⟩,
  ⟨2462, .support (SupportBatch8.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok35 (by rfl) (by rfl))⟩,
  ⟨2463, .support (SupportBatch8.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok35 (by rfl) (by rfl))⟩,
  ⟨2464, .support (SupportBatch8.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok35 (by rfl) (by rfl))⟩,
  ⟨2465, .support (SupportBatch8.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok36 (by rfl) (by rfl))⟩,
  ⟨2466, .support (SupportBatch8.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok36 (by rfl) (by rfl))⟩,
  ⟨2467, .support (SupportBatch8.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok36 (by rfl) (by rfl))⟩,
  ⟨2468, .support (SupportBatch8.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok36 (by rfl) (by rfl))⟩,
  ⟨2469, .support (SupportBatch8.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok37 (by rfl) (by rfl))⟩,
  ⟨2470, .support (SupportBatch8.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok37 (by rfl) (by rfl))⟩,
  ⟨2471, .positive (stress1Chunk_sound StressBatch1.ok0 2471 (by decide))⟩,
  ⟨2472, .support (SupportBatch8.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok37 (by rfl) (by rfl))⟩,
  ⟨2473, .positive (stress1Chunk_sound StressBatch1.ok0 2473 (by decide))⟩,
  ⟨2474, .support (SupportBatch8.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok37 (by rfl) (by rfl))⟩,
  ⟨2475, .positive (stress1Chunk_sound StressBatch1.ok0 2475 (by decide))⟩,
  ⟨2476, .support (SupportBatch8.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok38 (by rfl) (by rfl))⟩,
  ⟨2477, .support (SupportBatch8.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok38 (by rfl) (by rfl))⟩,
  ⟨2478, .support (SupportBatch8.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok38 (by rfl) (by rfl))⟩,
  ⟨2479, .support (SupportBatch8.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok38 (by rfl) (by rfl))⟩,
  ⟨2480, .support (SupportBatch8.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok39 (by rfl) (by rfl))⟩,
  ⟨2481, .positive (stress1Chunk_sound StressBatch1.ok0 2481 (by decide))⟩,
  ⟨2482, .support (SupportBatch8.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok39 (by rfl) (by rfl))⟩,
  ⟨2483, .support (SupportBatch8.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok39 (by rfl) (by rfl))⟩,
  ⟨2484, .support (SupportBatch8.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok39 (by rfl) (by rfl))⟩,
  ⟨2485, .support (SupportBatch8.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok40 (by rfl) (by rfl))⟩,
  ⟨2486, .support (SupportBatch8.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok40 (by rfl) (by rfl))⟩,
  ⟨2487, .support (SupportBatch8.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok40 (by rfl) (by rfl))⟩,
  ⟨2488, .support (SupportBatch8.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok40 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block32.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block32.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes32
