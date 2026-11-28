module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block33
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch8
public import LinePackings.Certificates.Cases.Order12.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes33
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨2489, .support (SupportBatch8.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok41 (by rfl) (by rfl))⟩,
  ⟨2490, .support (SupportBatch8.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok41 (by rfl) (by rfl))⟩,
  ⟨2491, .support (SupportBatch8.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok41 (by rfl) (by rfl))⟩,
  ⟨2492, .support (SupportBatch8.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok41 (by rfl) (by rfl))⟩,
  ⟨2493, .support (SupportBatch8.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok42 (by rfl) (by rfl))⟩,
  ⟨2494, .support (SupportBatch8.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok42 (by rfl) (by rfl))⟩,
  ⟨2495, .support (SupportBatch8.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok42 (by rfl) (by rfl))⟩,
  ⟨2496, .support (SupportBatch8.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok42 (by rfl) (by rfl))⟩,
  ⟨2497, .support (SupportBatch8.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok43 (by rfl) (by rfl))⟩,
  ⟨2498, .support (SupportBatch8.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok43 (by rfl) (by rfl))⟩,
  ⟨2499, .support (SupportBatch8.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok43 (by rfl) (by rfl))⟩,
  ⟨2500, .support (SupportBatch8.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok43 (by rfl) (by rfl))⟩,
  ⟨2501, .support (SupportBatch8.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok44 (by rfl) (by rfl))⟩,
  ⟨2502, .support (SupportBatch8.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok44 (by rfl) (by rfl))⟩,
  ⟨2503, .support (SupportBatch8.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok44 (by rfl) (by rfl))⟩,
  ⟨2504, .support (SupportBatch8.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok44 (by rfl) (by rfl))⟩,
  ⟨2505, .support (SupportBatch8.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok45 (by rfl) (by rfl))⟩,
  ⟨2506, .support (SupportBatch8.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok45 (by rfl) (by rfl))⟩,
  ⟨2507, .support (SupportBatch8.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok45 (by rfl) (by rfl))⟩,
  ⟨2508, .support (SupportBatch8.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok45 (by rfl) (by rfl))⟩,
  ⟨2509, .support (SupportBatch8.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok46 (by rfl) (by rfl))⟩,
  ⟨2510, .positive (stress1Chunk_sound StressBatch1.ok0 2510 (by decide))⟩,
  ⟨2511, .positive (stress1Chunk_sound StressBatch1.ok0 2511 (by decide))⟩,
  ⟨2512, .positive (stress1Chunk_sound StressBatch1.ok0 2512 (by decide))⟩,
  ⟨2513, .positive (stress1Chunk_sound StressBatch1.ok0 2513 (by decide))⟩,
  ⟨2514, .positive (stress1Chunk_sound StressBatch1.ok0 2514 (by decide))⟩,
  ⟨2515, .positive (stress1Chunk_sound StressBatch1.ok0 2515 (by decide))⟩,
  ⟨2516, .support (SupportBatch8.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok46 (by rfl) (by rfl))⟩,
  ⟨2517, .support (SupportBatch8.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok46 (by rfl) (by rfl))⟩,
  ⟨2518, .support (SupportBatch8.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok46 (by rfl) (by rfl))⟩,
  ⟨2519, .support (SupportBatch8.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok47 (by rfl) (by rfl))⟩,
  ⟨2520, .support (SupportBatch8.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok47 (by rfl) (by rfl))⟩,
  ⟨2521, .support (SupportBatch8.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok47 (by rfl) (by rfl))⟩,
  ⟨2522, .support (SupportBatch8.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok47 (by rfl) (by rfl))⟩,
  ⟨2523, .support (SupportBatch8.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok48 (by rfl) (by rfl))⟩,
  ⟨2524, .support (SupportBatch8.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok48 (by rfl) (by rfl))⟩,
  ⟨2525, .support (SupportBatch8.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok48 (by rfl) (by rfl))⟩,
  ⟨2526, .support (SupportBatch8.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok48 (by rfl) (by rfl))⟩,
  ⟨2527, .support (SupportBatch8.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok49 (by rfl) (by rfl))⟩,
  ⟨2528, .support (SupportBatch8.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok49 (by rfl) (by rfl))⟩,
  ⟨2529, .support (SupportBatch8.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok49 (by rfl) (by rfl))⟩,
  ⟨2530, .support (SupportBatch8.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok49 (by rfl) (by rfl))⟩,
  ⟨2531, .support (SupportBatch9.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok0 (by rfl) (by rfl))⟩,
  ⟨2532, .support (SupportBatch9.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok0 (by rfl) (by rfl))⟩,
  ⟨2533, .support (SupportBatch9.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok0 (by rfl) (by rfl))⟩,
  ⟨2534, .support (SupportBatch9.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok0 (by rfl) (by rfl))⟩,
  ⟨2535, .support (SupportBatch9.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok1 (by rfl) (by rfl))⟩,
  ⟨2536, .support (SupportBatch9.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok1 (by rfl) (by rfl))⟩,
  ⟨2537, .positive (stress1Chunk_sound StressBatch1.ok0 2537 (by decide))⟩,
  ⟨2538, .support (SupportBatch9.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok1 (by rfl) (by rfl))⟩,
  ⟨2539, .support (SupportBatch9.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok1 (by rfl) (by rfl))⟩,
  ⟨2540, .support (SupportBatch9.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok2 (by rfl) (by rfl))⟩,
  ⟨2541, .support (SupportBatch9.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok2 (by rfl) (by rfl))⟩,
  ⟨2542, .support (SupportBatch9.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok2 (by rfl) (by rfl))⟩,
  ⟨2543, .positive (stress1Chunk_sound StressBatch1.ok0 2543 (by decide))⟩,
  ⟨2544, .support (SupportBatch9.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok2 (by rfl) (by rfl))⟩,
  ⟨2545, .support (SupportBatch9.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok3 (by rfl) (by rfl))⟩,
  ⟨2546, .support (SupportBatch9.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok3 (by rfl) (by rfl))⟩,
  ⟨2547, .support (SupportBatch9.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok3 (by rfl) (by rfl))⟩,
  ⟨2548, .support (SupportBatch9.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok3 (by rfl) (by rfl))⟩,
  ⟨2549, .support (SupportBatch9.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok4 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block33.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block33.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes33
