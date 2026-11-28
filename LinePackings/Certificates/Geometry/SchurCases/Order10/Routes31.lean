module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block31
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch3

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes31
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨2661, .support (SupportBatch3.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok35 (by rfl) (by rfl))⟩,
  ⟨2662, .positive (stress1Chunk_sound StressBatch0.ok7 2662 (by decide))⟩,
  ⟨2663, .support (SupportBatch3.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok35 (by rfl) (by rfl))⟩,
  ⟨2664, .support (SupportBatch3.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok36 (by rfl) (by rfl))⟩,
  ⟨2665, .support (SupportBatch3.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok36 (by rfl) (by rfl))⟩,
  ⟨2666, .support (SupportBatch3.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok36 (by rfl) (by rfl))⟩,
  ⟨2668, .support (SupportBatch3.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok36 (by rfl) (by rfl))⟩,
  ⟨2669, .positive (stress1Chunk_sound StressBatch0.ok7 2669 (by decide))⟩,
  ⟨2670, .positive (stress1Chunk_sound StressBatch0.ok7 2670 (by decide))⟩,
  ⟨2672, .support (SupportBatch3.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok37 (by rfl) (by rfl))⟩,
  ⟨2677, .support (SupportBatch3.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok37 (by rfl) (by rfl))⟩,
  ⟨2681, .support (SupportBatch3.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok38 (by rfl) (by rfl))⟩,
  ⟨2683, .support (SupportBatch3.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok38 (by rfl) (by rfl))⟩,
  ⟨2684, .positive (stress1Chunk_sound StressBatch0.ok7 2684 (by decide))⟩,
  ⟨2685, .support (SupportBatch3.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok38 (by rfl) (by rfl))⟩,
  ⟨2686, .support (SupportBatch3.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok39 (by rfl) (by rfl))⟩,
  ⟨2687, .support (SupportBatch3.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok39 (by rfl) (by rfl))⟩,
  ⟨2688, .support (SupportBatch3.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok39 (by rfl) (by rfl))⟩,
  ⟨2689, .support (SupportBatch3.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok39 (by rfl) (by rfl))⟩,
  ⟨2690, .support (SupportBatch3.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok40 (by rfl) (by rfl))⟩,
  ⟨2691, .support (SupportBatch3.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok40 (by rfl) (by rfl))⟩,
  ⟨2692, .positive (stress1Chunk_sound StressBatch0.ok7 2692 (by decide))⟩,
  ⟨2693, .positive (stress1Chunk_sound StressBatch0.ok7 2693 (by decide))⟩]

theorem accepted : ∀ r ∈ Block31.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block31.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes31
