module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block36
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes36
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨2654, .support (SupportBatch9.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok26 (by rfl) (by rfl))⟩,
  ⟨2655, .support (SupportBatch9.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok26 (by rfl) (by rfl))⟩,
  ⟨2656, .support (SupportBatch9.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok26 (by rfl) (by rfl))⟩,
  ⟨2657, .support (SupportBatch9.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok27 (by rfl) (by rfl))⟩,
  ⟨2658, .support (SupportBatch9.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok27 (by rfl) (by rfl))⟩,
  ⟨2659, .support (SupportBatch9.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok27 (by rfl) (by rfl))⟩,
  ⟨2660, .support (SupportBatch9.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok27 (by rfl) (by rfl))⟩,
  ⟨2661, .support (SupportBatch9.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok28 (by rfl) (by rfl))⟩,
  ⟨2662, .support (SupportBatch9.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok28 (by rfl) (by rfl))⟩,
  ⟨2663, .support (SupportBatch9.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok28 (by rfl) (by rfl))⟩,
  ⟨2664, .support (SupportBatch9.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok28 (by rfl) (by rfl))⟩,
  ⟨2665, .support (SupportBatch9.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok29 (by rfl) (by rfl))⟩,
  ⟨2666, .support (SupportBatch9.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok29 (by rfl) (by rfl))⟩,
  ⟨2667, .support (SupportBatch9.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok29 (by rfl) (by rfl))⟩,
  ⟨2668, .support (SupportBatch9.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok29 (by rfl) (by rfl))⟩,
  ⟨2669, .support (SupportBatch9.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok30 (by rfl) (by rfl))⟩,
  ⟨2670, .support (SupportBatch9.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok30 (by rfl) (by rfl))⟩,
  ⟨2671, .support (SupportBatch9.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok30 (by rfl) (by rfl))⟩,
  ⟨2672, .positive (stress1Chunk_sound StressBatch1.ok1 2672 (by decide))⟩,
  ⟨2673, .positive (stress1Chunk_sound StressBatch1.ok1 2673 (by decide))⟩,
  ⟨2674, .support (SupportBatch9.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok30 (by rfl) (by rfl))⟩,
  ⟨2675, .support (SupportBatch9.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok31 (by rfl) (by rfl))⟩,
  ⟨2676, .support (SupportBatch9.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok31 (by rfl) (by rfl))⟩,
  ⟨2677, .support (SupportBatch9.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok31 (by rfl) (by rfl))⟩,
  ⟨2678, .support (SupportBatch9.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok31 (by rfl) (by rfl))⟩,
  ⟨2679, .support (SupportBatch9.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok32 (by rfl) (by rfl))⟩,
  ⟨2680, .support (SupportBatch9.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok32 (by rfl) (by rfl))⟩,
  ⟨2681, .support (SupportBatch9.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok32 (by rfl) (by rfl))⟩,
  ⟨2682, .support (SupportBatch9.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok32 (by rfl) (by rfl))⟩,
  ⟨2683, .support (SupportBatch9.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok33 (by rfl) (by rfl))⟩,
  ⟨2684, .support (SupportBatch9.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok33 (by rfl) (by rfl))⟩,
  ⟨2685, .support (SupportBatch9.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok33 (by rfl) (by rfl))⟩,
  ⟨2686, .support (SupportBatch9.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok33 (by rfl) (by rfl))⟩,
  ⟨2687, .support (SupportBatch9.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok34 (by rfl) (by rfl))⟩,
  ⟨2688, .support (SupportBatch9.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok34 (by rfl) (by rfl))⟩,
  ⟨2689, .support (SupportBatch9.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok34 (by rfl) (by rfl))⟩,
  ⟨2690, .support (SupportBatch9.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok34 (by rfl) (by rfl))⟩,
  ⟨2691, .support (SupportBatch9.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok35 (by rfl) (by rfl))⟩,
  ⟨2692, .support (SupportBatch9.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok35 (by rfl) (by rfl))⟩,
  ⟨2693, .support (SupportBatch9.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok35 (by rfl) (by rfl))⟩,
  ⟨2694, .support (SupportBatch9.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok35 (by rfl) (by rfl))⟩,
  ⟨2695, .support (SupportBatch9.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok36 (by rfl) (by rfl))⟩,
  ⟨2696, .support (SupportBatch9.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok36 (by rfl) (by rfl))⟩,
  ⟨2697, .support (SupportBatch9.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok36 (by rfl) (by rfl))⟩,
  ⟨2698, .support (SupportBatch9.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok36 (by rfl) (by rfl))⟩,
  ⟨2699, .support (SupportBatch9.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok37 (by rfl) (by rfl))⟩,
  ⟨2700, .support (SupportBatch9.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok37 (by rfl) (by rfl))⟩,
  ⟨2701, .support (SupportBatch9.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok37 (by rfl) (by rfl))⟩,
  ⟨2702, .support (SupportBatch9.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok37 (by rfl) (by rfl))⟩,
  ⟨2703, .support (SupportBatch9.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok38 (by rfl) (by rfl))⟩,
  ⟨2704, .support (SupportBatch9.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok38 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block36.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block36.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes36
