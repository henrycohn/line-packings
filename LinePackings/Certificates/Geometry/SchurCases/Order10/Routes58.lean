module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block58
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch6

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes58
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨4379, .positive (stress1Chunk_sound StressBatch0.ok12 4379 (by decide))⟩,
  ⟨4380, .support (SupportBatch6.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok30 (by rfl) (by rfl))⟩,
  ⟨4381, .support (SupportBatch6.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok30 (by rfl) (by rfl))⟩,
  ⟨4383, .support (SupportBatch6.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok30 (by rfl) (by rfl))⟩,
  ⟨4391, .support (SupportBatch6.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok30 (by rfl) (by rfl))⟩,
  ⟨4393, .support (SupportBatch6.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok31 (by rfl) (by rfl))⟩,
  ⟨4394, .support (SupportBatch6.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok31 (by rfl) (by rfl))⟩,
  ⟨4395, .support (SupportBatch6.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok31 (by rfl) (by rfl))⟩,
  ⟨4398, .support (SupportBatch6.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok31 (by rfl) (by rfl))⟩,
  ⟨4399, .support (SupportBatch6.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok32 (by rfl) (by rfl))⟩,
  ⟨4418, .support (SupportBatch6.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok32 (by rfl) (by rfl))⟩,
  ⟨4422, .support (SupportBatch6.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok32 (by rfl) (by rfl))⟩,
  ⟨4423, .support (SupportBatch6.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok33 (by rfl) (by rfl))⟩,
  ⟨4424, .support (SupportBatch6.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok33 (by rfl) (by rfl))⟩,
  ⟨4426, .support (SupportBatch6.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok33 (by rfl) (by rfl))⟩,
  ⟨4427, .positive (stress1Chunk_sound StressBatch0.ok12 4427 (by decide))⟩,
  ⟨4428, .support (SupportBatch6.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok33 (by rfl) (by rfl))⟩,
  ⟨4429, .support (SupportBatch6.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok34 (by rfl) (by rfl))⟩,
  ⟨4431, .support (SupportBatch6.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok34 (by rfl) (by rfl))⟩,
  ⟨4437, .support (SupportBatch6.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok34 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block58.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block58.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes58
