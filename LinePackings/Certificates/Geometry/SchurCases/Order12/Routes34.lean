module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block34
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes34
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨2550, .support (SupportBatch9.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok4 (by rfl) (by rfl))⟩,
  ⟨2551, .support (SupportBatch9.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok4 (by rfl) (by rfl))⟩,
  ⟨2552, .support (SupportBatch9.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok4 (by rfl) (by rfl))⟩,
  ⟨2553, .positive (stress1Chunk_sound StressBatch1.ok0 2553 (by decide))⟩,
  ⟨2554, .support (SupportBatch9.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok5 (by rfl) (by rfl))⟩,
  ⟨2555, .support (SupportBatch9.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok5 (by rfl) (by rfl))⟩,
  ⟨2556, .positive (stress1Chunk_sound StressBatch1.ok0 2556 (by decide))⟩,
  ⟨2557, .support (SupportBatch9.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok5 (by rfl) (by rfl))⟩,
  ⟨2558, .support (SupportBatch9.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok5 (by rfl) (by rfl))⟩,
  ⟨2559, .support (SupportBatch9.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok6 (by rfl) (by rfl))⟩,
  ⟨2560, .support (SupportBatch9.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok6 (by rfl) (by rfl))⟩,
  ⟨2561, .support (SupportBatch9.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok6 (by rfl) (by rfl))⟩,
  ⟨2562, .support (SupportBatch9.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok6 (by rfl) (by rfl))⟩,
  ⟨2563, .support (SupportBatch9.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok7 (by rfl) (by rfl))⟩,
  ⟨2564, .support (SupportBatch9.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok7 (by rfl) (by rfl))⟩,
  ⟨2565, .positive (stress1Chunk_sound StressBatch1.ok0 2565 (by decide))⟩,
  ⟨2566, .support (SupportBatch9.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok7 (by rfl) (by rfl))⟩,
  ⟨2567, .support (SupportBatch9.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok7 (by rfl) (by rfl))⟩,
  ⟨2568, .support (SupportBatch9.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok8 (by rfl) (by rfl))⟩,
  ⟨2569, .support (SupportBatch9.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok8 (by rfl) (by rfl))⟩,
  ⟨2570, .support (SupportBatch9.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok8 (by rfl) (by rfl))⟩,
  ⟨2571, .support (SupportBatch9.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok8 (by rfl) (by rfl))⟩,
  ⟨2572, .support (SupportBatch9.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok9 (by rfl) (by rfl))⟩,
  ⟨2573, .support (SupportBatch9.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok9 (by rfl) (by rfl))⟩,
  ⟨2574, .support (SupportBatch9.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok9 (by rfl) (by rfl))⟩,
  ⟨2575, .support (SupportBatch9.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok9 (by rfl) (by rfl))⟩,
  ⟨2576, .support (SupportBatch9.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok10 (by rfl) (by rfl))⟩,
  ⟨2577, .support (SupportBatch9.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok10 (by rfl) (by rfl))⟩,
  ⟨2578, .positive (stress1Chunk_sound StressBatch1.ok0 2578 (by decide))⟩,
  ⟨2579, .support (SupportBatch9.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok10 (by rfl) (by rfl))⟩,
  ⟨2580, .support (SupportBatch9.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok10 (by rfl) (by rfl))⟩,
  ⟨2581, .support (SupportBatch9.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok11 (by rfl) (by rfl))⟩,
  ⟨2582, .support (SupportBatch9.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok11 (by rfl) (by rfl))⟩,
  ⟨2583, .positive (stress1Chunk_sound StressBatch1.ok0 2583 (by decide))⟩,
  ⟨2584, .support (SupportBatch9.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok11 (by rfl) (by rfl))⟩,
  ⟨2585, .support (SupportBatch9.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok11 (by rfl) (by rfl))⟩,
  ⟨2586, .support (SupportBatch9.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok12 (by rfl) (by rfl))⟩,
  ⟨2587, .support (SupportBatch9.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok12 (by rfl) (by rfl))⟩,
  ⟨2588, .support (SupportBatch9.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok12 (by rfl) (by rfl))⟩,
  ⟨2589, .positive (stress1Chunk_sound StressBatch1.ok0 2589 (by decide))⟩,
  ⟨2590, .support (SupportBatch9.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok12 (by rfl) (by rfl))⟩,
  ⟨2591, .support (SupportBatch9.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok13 (by rfl) (by rfl))⟩,
  ⟨2592, .support (SupportBatch9.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok13 (by rfl) (by rfl))⟩,
  ⟨2593, .support (SupportBatch9.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok13 (by rfl) (by rfl))⟩,
  ⟨2594, .support (SupportBatch9.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok13 (by rfl) (by rfl))⟩,
  ⟨2595, .support (SupportBatch9.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok14 (by rfl) (by rfl))⟩,
  ⟨2596, .support (SupportBatch9.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok14 (by rfl) (by rfl))⟩,
  ⟨2597, .positive (stress1Chunk_sound StressBatch1.ok1 2597 (by decide))⟩,
  ⟨2598, .support (SupportBatch9.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok14 (by rfl) (by rfl))⟩,
  ⟨2599, .positive (stress1Chunk_sound StressBatch1.ok1 2599 (by decide))⟩,
  ⟨2600, .support (SupportBatch9.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok14 (by rfl) (by rfl))⟩,
  ⟨2601, .support (SupportBatch9.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok15 (by rfl) (by rfl))⟩,
  ⟨2602, .support (SupportBatch9.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok15 (by rfl) (by rfl))⟩,
  ⟨2603, .support (SupportBatch9.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok15 (by rfl) (by rfl))⟩,
  ⟨2604, .support (SupportBatch9.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok15 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block34.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block34.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes34
