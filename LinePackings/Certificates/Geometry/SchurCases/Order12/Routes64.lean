module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block64
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch15

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes64
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨4557, .support (SupportBatch15.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok32 (by rfl) (by rfl))⟩,
  ⟨4559, .support (SupportBatch15.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok33 (by rfl) (by rfl))⟩,
  ⟨4560, .support (SupportBatch15.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok33 (by rfl) (by rfl))⟩,
  ⟨4561, .support (SupportBatch15.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok33 (by rfl) (by rfl))⟩,
  ⟨4562, .support (SupportBatch15.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok33 (by rfl) (by rfl))⟩,
  ⟨4563, .support (SupportBatch15.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok34 (by rfl) (by rfl))⟩,
  ⟨4564, .support (SupportBatch15.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok34 (by rfl) (by rfl))⟩,
  ⟨4565, .support (SupportBatch15.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok34 (by rfl) (by rfl))⟩,
  ⟨4566, .support (SupportBatch15.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok34 (by rfl) (by rfl))⟩,
  ⟨4567, .support (SupportBatch15.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok35 (by rfl) (by rfl))⟩,
  ⟨4569, .support (SupportBatch15.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok35 (by rfl) (by rfl))⟩,
  ⟨4571, .support (SupportBatch15.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok35 (by rfl) (by rfl))⟩,
  ⟨4572, .positive (stress1Chunk_sound StressBatch1.ok2 4572 (by decide))⟩,
  ⟨4573, .support (SupportBatch15.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok35 (by rfl) (by rfl))⟩,
  ⟨4574, .support (SupportBatch15.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok36 (by rfl) (by rfl))⟩,
  ⟨4575, .support (SupportBatch15.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok36 (by rfl) (by rfl))⟩,
  ⟨4576, .support (SupportBatch15.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok36 (by rfl) (by rfl))⟩,
  ⟨4577, .support (SupportBatch15.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok36 (by rfl) (by rfl))⟩,
  ⟨4578, .support (SupportBatch15.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok37 (by rfl) (by rfl))⟩,
  ⟨4581, .support (SupportBatch15.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok37 (by rfl) (by rfl))⟩,
  ⟨4582, .support (SupportBatch15.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok37 (by rfl) (by rfl))⟩,
  ⟨4583, .support (SupportBatch15.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok37 (by rfl) (by rfl))⟩,
  ⟨4584, .positive (stress1Chunk_sound StressBatch1.ok2 4584 (by decide))⟩,
  ⟨4585, .support (SupportBatch15.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok38 (by rfl) (by rfl))⟩,
  ⟨4586, .support (SupportBatch15.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok38 (by rfl) (by rfl))⟩,
  ⟨4587, .support (SupportBatch15.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok38 (by rfl) (by rfl))⟩,
  ⟨4588, .support (SupportBatch15.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok38 (by rfl) (by rfl))⟩,
  ⟨4589, .support (SupportBatch15.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok39 (by rfl) (by rfl))⟩,
  ⟨4590, .positive (stress1Chunk_sound StressBatch1.ok2 4590 (by decide))⟩,
  ⟨4591, .support (SupportBatch15.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok39 (by rfl) (by rfl))⟩,
  ⟨4592, .support (SupportBatch15.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok39 (by rfl) (by rfl))⟩,
  ⟨4593, .support (SupportBatch15.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok39 (by rfl) (by rfl))⟩,
  ⟨4594, .support (SupportBatch15.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok40 (by rfl) (by rfl))⟩,
  ⟨4595, .support (SupportBatch15.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok40 (by rfl) (by rfl))⟩,
  ⟨4596, .support (SupportBatch15.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok40 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block64.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block64.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes64
