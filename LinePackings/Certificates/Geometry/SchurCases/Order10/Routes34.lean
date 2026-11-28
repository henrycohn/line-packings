module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block34
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch4

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes34
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨2757, .support (SupportBatch4.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok0 (by rfl) (by rfl))⟩,
  ⟨2758, .positive (stress1Chunk_sound StressBatch0.ok8 2758 (by decide))⟩,
  ⟨2759, .support (SupportBatch4.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok0 (by rfl) (by rfl))⟩,
  ⟨2760, .support (SupportBatch4.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok1 (by rfl) (by rfl))⟩,
  ⟨2763, .support (SupportBatch4.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok1 (by rfl) (by rfl))⟩,
  ⟨2766, .support (SupportBatch4.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok1 (by rfl) (by rfl))⟩,
  ⟨2767, .support (SupportBatch4.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok2 (by rfl) (by rfl))⟩,
  ⟨2769, .support (SupportBatch4.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok2 (by rfl) (by rfl))⟩,
  ⟨2770, .support (SupportBatch4.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok2 (by rfl) (by rfl))⟩,
  ⟨2772, .positive (stress1Chunk_sound StressBatch0.ok8 2772 (by decide))⟩,
  ⟨2773, .positive (stress1Chunk_sound StressBatch0.ok8 2773 (by decide))⟩,
  ⟨2774, .support (SupportBatch4.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok3 (by rfl) (by rfl))⟩,
  ⟨2775, .support (SupportBatch4.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok3 (by rfl) (by rfl))⟩,
  ⟨2776, .positive (stress1Chunk_sound StressBatch0.ok8 2776 (by decide))⟩,
  ⟨2777, .support (SupportBatch4.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok3 (by rfl) (by rfl))⟩,
  ⟨2778, .support (SupportBatch4.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok3 (by rfl) (by rfl))⟩,
  ⟨2779, .support (SupportBatch4.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok4 (by rfl) (by rfl))⟩,
  ⟨2780, .support (SupportBatch4.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok4 (by rfl) (by rfl))⟩,
  ⟨2781, .support (SupportBatch4.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok4 (by rfl) (by rfl))⟩,
  ⟨2782, .support (SupportBatch4.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok4 (by rfl) (by rfl))⟩,
  ⟨2784, .support (SupportBatch4.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok5 (by rfl) (by rfl))⟩,
  ⟨2785, .support (SupportBatch4.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block34.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block34.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes34
