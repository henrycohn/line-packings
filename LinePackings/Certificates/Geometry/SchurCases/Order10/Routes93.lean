module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block93
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch1
public import LinePackings.Certificates.Cases.Order10.SupportBatch10

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes93
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨12823, .support (SupportBatch10.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok29 (by rfl) (by rfl))⟩,
  ⟨12824, .positive (stress1Chunk_sound StressBatch1.ok1 12824 (by decide))⟩,
  ⟨12825, .support (SupportBatch10.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok29 (by rfl) (by rfl))⟩,
  ⟨12826, .support (SupportBatch10.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok29 (by rfl) (by rfl))⟩,
  ⟨12827, .support (SupportBatch10.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok30 (by rfl) (by rfl))⟩,
  ⟨12832, .support (SupportBatch10.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok30 (by rfl) (by rfl))⟩,
  ⟨12833, .support (SupportBatch10.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok30 (by rfl) (by rfl))⟩,
  ⟨12838, .positive (stress1Chunk_sound StressBatch1.ok1 12838 (by decide))⟩,
  ⟨12839, .support (SupportBatch10.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok30 (by rfl) (by rfl))⟩,
  ⟨12843, .support (SupportBatch10.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok31 (by rfl) (by rfl))⟩,
  ⟨12844, .support (SupportBatch10.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok31 (by rfl) (by rfl))⟩,
  ⟨12847, .support (SupportBatch10.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok31 (by rfl) (by rfl))⟩,
  ⟨12848, .support (SupportBatch10.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok31 (by rfl) (by rfl))⟩,
  ⟨12849, .support (SupportBatch10.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok32 (by rfl) (by rfl))⟩,
  ⟨12850, .support (SupportBatch10.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok32 (by rfl) (by rfl))⟩,
  ⟨12851, .positive (stress1Chunk_sound StressBatch1.ok1 12851 (by decide))⟩,
  ⟨12857, .support (SupportBatch10.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok33 (by rfl) (by rfl))⟩,
  ⟨12860, .support (SupportBatch10.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok33 (by rfl) (by rfl))⟩,
  ⟨12861, .support (SupportBatch10.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok33 (by rfl) (by rfl))⟩,
  ⟨12867, .support (SupportBatch10.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok34 (by rfl) (by rfl))⟩,
  ⟨12868, .support (SupportBatch10.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok34 (by rfl) (by rfl))⟩,
  ⟨12869, .support (SupportBatch10.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok35 (by rfl) (by rfl))⟩,
  ⟨12870, .support (SupportBatch10.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok35 (by rfl) (by rfl))⟩,
  ⟨12872, .support (SupportBatch10.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok35 (by rfl) (by rfl))⟩,
  ⟨12882, .support (SupportBatch10.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok35 (by rfl) (by rfl))⟩,
  ⟨12914, .support (SupportBatch10.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok36 (by rfl) (by rfl))⟩,
  ⟨12930, .support (SupportBatch10.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok36 (by rfl) (by rfl))⟩,
  ⟨12940, .support (SupportBatch10.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok36 (by rfl) (by rfl))⟩,
  ⟨12971, .support (SupportBatch10.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok36 (by rfl) (by rfl))⟩,
  ⟨12973, .support (SupportBatch10.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok37 (by rfl) (by rfl))⟩,
  ⟨12977, .support (SupportBatch10.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok37 (by rfl) (by rfl))⟩,
  ⟨12994, .support (SupportBatch10.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok37 (by rfl) (by rfl))⟩,
  ⟨13000, .support (SupportBatch10.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok37 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block93.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block93.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes93
