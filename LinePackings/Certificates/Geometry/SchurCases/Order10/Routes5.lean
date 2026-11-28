module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block5
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch0

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes5
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨364, .positive (stress1Chunk_sound StressBatch0.ok2 364 (by decide))⟩,
  ⟨365, .support (SupportBatch0.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok30 (by rfl) (by rfl))⟩,
  ⟨366, .support (SupportBatch0.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok30 (by rfl) (by rfl))⟩,
  ⟨368, .support (SupportBatch0.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok30 (by rfl) (by rfl))⟩,
  ⟨369, .positive (stress1Chunk_sound StressBatch0.ok2 369 (by decide))⟩,
  ⟨370, .support (SupportBatch0.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok30 (by rfl) (by rfl))⟩,
  ⟨371, .support (SupportBatch0.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok31 (by rfl) (by rfl))⟩,
  ⟨372, .support (SupportBatch0.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok31 (by rfl) (by rfl))⟩,
  ⟨374, .positive (stress1Chunk_sound StressBatch0.ok2 374 (by decide))⟩,
  ⟨375, .support (SupportBatch0.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok31 (by rfl) (by rfl))⟩,
  ⟨376, .support (SupportBatch0.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok31 (by rfl) (by rfl))⟩,
  ⟨377, .support (SupportBatch0.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok32 (by rfl) (by rfl))⟩,
  ⟨378, .support (SupportBatch0.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok32 (by rfl) (by rfl))⟩,
  ⟨393, .support (SupportBatch0.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok32 (by rfl) (by rfl))⟩,
  ⟨396, .support (SupportBatch0.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok32 (by rfl) (by rfl))⟩,
  ⟨405, .support (SupportBatch0.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok33 (by rfl) (by rfl))⟩,
  ⟨406, .support (SupportBatch0.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok33 (by rfl) (by rfl))⟩,
  ⟨407, .support (SupportBatch0.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok33 (by rfl) (by rfl))⟩,
  ⟨413, .support (SupportBatch0.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok33 (by rfl) (by rfl))⟩,
  ⟨418, .support (SupportBatch0.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok34 (by rfl) (by rfl))⟩,
  ⟨420, .support (SupportBatch0.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok34 (by rfl) (by rfl))⟩,
  ⟨421, .support (SupportBatch0.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok34 (by rfl) (by rfl))⟩,
  ⟨425, .support (SupportBatch0.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok34 (by rfl) (by rfl))⟩,
  ⟨437, .support (SupportBatch0.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok35 (by rfl) (by rfl))⟩,
  ⟨439, .support (SupportBatch0.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok35 (by rfl) (by rfl))⟩,
  ⟨443, .support (SupportBatch0.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block5.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block5.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes5
