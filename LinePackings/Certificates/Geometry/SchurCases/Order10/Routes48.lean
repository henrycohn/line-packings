module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block48
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch5

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes48
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨3942, .support (SupportBatch5.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok31 (by rfl) (by rfl))⟩,
  ⟨3943, .support (SupportBatch5.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok31 (by rfl) (by rfl))⟩,
  ⟨3945, .support (SupportBatch5.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok31 (by rfl) (by rfl))⟩,
  ⟨3947, .support (SupportBatch5.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok32 (by rfl) (by rfl))⟩,
  ⟨3949, .support (SupportBatch5.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok32 (by rfl) (by rfl))⟩,
  ⟨3950, .support (SupportBatch5.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok32 (by rfl) (by rfl))⟩,
  ⟨3955, .support (SupportBatch5.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok32 (by rfl) (by rfl))⟩,
  ⟨3963, .support (SupportBatch5.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok33 (by rfl) (by rfl))⟩,
  ⟨3970, .support (SupportBatch5.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok33 (by rfl) (by rfl))⟩,
  ⟨3973, .support (SupportBatch5.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok33 (by rfl) (by rfl))⟩,
  ⟨3975, .support (SupportBatch5.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok34 (by rfl) (by rfl))⟩,
  ⟨3977, .support (SupportBatch5.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok34 (by rfl) (by rfl))⟩,
  ⟨3978, .positive (stress1Chunk_sound StressBatch0.ok11 3978 (by decide))⟩,
  ⟨3979, .positive (stress1Chunk_sound StressBatch0.ok11 3979 (by decide))⟩,
  ⟨3981, .support (SupportBatch5.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok35 (by rfl) (by rfl))⟩,
  ⟨3982, .positive (stress1Chunk_sound StressBatch0.ok11 3982 (by decide))⟩,
  ⟨3983, .support (SupportBatch5.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok35 (by rfl) (by rfl))⟩,
  ⟨3984, .support (SupportBatch5.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok35 (by rfl) (by rfl))⟩,
  ⟨3985, .positive (stress1Chunk_sound StressBatch0.ok11 3985 (by decide))⟩,
  ⟨3986, .support (SupportBatch5.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block48.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block48.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes48
