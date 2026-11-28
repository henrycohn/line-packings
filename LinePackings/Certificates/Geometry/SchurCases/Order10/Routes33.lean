module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block33
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch3
public import LinePackings.Certificates.Cases.Order10.SupportBatch4

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes33
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨2726, .positive (stress1Chunk_sound StressBatch0.ok8 2726 (by decide))⟩,
  ⟨2727, .support (SupportBatch3.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok45 (by rfl) (by rfl))⟩,
  ⟨2728, .support (SupportBatch3.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok45 (by rfl) (by rfl))⟩,
  ⟨2729, .support (SupportBatch3.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok46 (by rfl) (by rfl))⟩,
  ⟨2731, .support (SupportBatch3.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok46 (by rfl) (by rfl))⟩,
  ⟨2732, .support (SupportBatch3.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok46 (by rfl) (by rfl))⟩,
  ⟨2733, .support (SupportBatch3.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok46 (by rfl) (by rfl))⟩,
  ⟨2734, .support (SupportBatch3.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok47 (by rfl) (by rfl))⟩,
  ⟨2735, .support (SupportBatch3.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok47 (by rfl) (by rfl))⟩,
  ⟨2736, .support (SupportBatch3.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok47 (by rfl) (by rfl))⟩,
  ⟨2737, .positive (stress1Chunk_sound StressBatch0.ok8 2737 (by decide))⟩,
  ⟨2738, .positive (stress1Chunk_sound StressBatch0.ok8 2738 (by decide))⟩,
  ⟨2739, .support (SupportBatch3.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok47 (by rfl) (by rfl))⟩,
  ⟨2740, .support (SupportBatch3.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok48 (by rfl) (by rfl))⟩,
  ⟨2741, .positive (stress1Chunk_sound StressBatch0.ok8 2741 (by decide))⟩,
  ⟨2742, .support (SupportBatch3.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok48 (by rfl) (by rfl))⟩,
  ⟨2743, .support (SupportBatch3.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok48 (by rfl) (by rfl))⟩,
  ⟨2744, .support (SupportBatch3.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok48 (by rfl) (by rfl))⟩,
  ⟨2747, .support (SupportBatch3.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok49 (by rfl) (by rfl))⟩,
  ⟨2748, .positive (stress1Chunk_sound StressBatch0.ok8 2748 (by decide))⟩,
  ⟨2750, .support (SupportBatch3.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok49 (by rfl) (by rfl))⟩,
  ⟨2751, .support (SupportBatch3.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok49 (by rfl) (by rfl))⟩,
  ⟨2755, .positive (stress1Chunk_sound StressBatch0.ok8 2755 (by decide))⟩,
  ⟨2756, .support (SupportBatch4.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok0 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block33.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block33.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes33
