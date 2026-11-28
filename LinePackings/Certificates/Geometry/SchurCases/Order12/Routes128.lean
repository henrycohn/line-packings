module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block128
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch30

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes128
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨8634, .support (SupportBatch30.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok29 (by rfl) (by rfl))⟩,
  ⟨8635, .support (SupportBatch30.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok29 (by rfl) (by rfl))⟩,
  ⟨8636, .support (SupportBatch30.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok30 (by rfl) (by rfl))⟩,
  ⟨8637, .support (SupportBatch30.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok30 (by rfl) (by rfl))⟩,
  ⟨8638, .support (SupportBatch30.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok30 (by rfl) (by rfl))⟩,
  ⟨8639, .support (SupportBatch30.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok30 (by rfl) (by rfl))⟩,
  ⟨8640, .support (SupportBatch30.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok31 (by rfl) (by rfl))⟩,
  ⟨8641, .support (SupportBatch30.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok31 (by rfl) (by rfl))⟩,
  ⟨8642, .support (SupportBatch30.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok31 (by rfl) (by rfl))⟩,
  ⟨8643, .support (SupportBatch30.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok31 (by rfl) (by rfl))⟩,
  ⟨8644, .positive (stress1Chunk_sound StressBatch2.ok4 8644 (by decide))⟩,
  ⟨8645, .support (SupportBatch30.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok32 (by rfl) (by rfl))⟩,
  ⟨8646, .support (SupportBatch30.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok32 (by rfl) (by rfl))⟩,
  ⟨8647, .support (SupportBatch30.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok32 (by rfl) (by rfl))⟩,
  ⟨8648, .support (SupportBatch30.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok32 (by rfl) (by rfl))⟩,
  ⟨8649, .support (SupportBatch30.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok33 (by rfl) (by rfl))⟩,
  ⟨8651, .support (SupportBatch30.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok33 (by rfl) (by rfl))⟩,
  ⟨8652, .support (SupportBatch30.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok33 (by rfl) (by rfl))⟩,
  ⟨8653, .support (SupportBatch30.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok33 (by rfl) (by rfl))⟩,
  ⟨8654, .support (SupportBatch30.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok34 (by rfl) (by rfl))⟩,
  ⟨8655, .support (SupportBatch30.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok34 (by rfl) (by rfl))⟩,
  ⟨8656, .support (SupportBatch30.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok34 (by rfl) (by rfl))⟩,
  ⟨8658, .support (SupportBatch30.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok34 (by rfl) (by rfl))⟩,
  ⟨8659, .support (SupportBatch30.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok35 (by rfl) (by rfl))⟩,
  ⟨8660, .support (SupportBatch30.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok35 (by rfl) (by rfl))⟩,
  ⟨8662, .support (SupportBatch30.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok35 (by rfl) (by rfl))⟩,
  ⟨8663, .support (SupportBatch30.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok35 (by rfl) (by rfl))⟩,
  ⟨8664, .support (SupportBatch30.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok36 (by rfl) (by rfl))⟩,
  ⟨8665, .support (SupportBatch30.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok36 (by rfl) (by rfl))⟩,
  ⟨8666, .support (SupportBatch30.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok36 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block128.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block128.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes128
