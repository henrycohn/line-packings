module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block140
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch32

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes140
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9117, .support (SupportBatch32.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok29 (by rfl) (by rfl))⟩,
  ⟨9118, .support (SupportBatch32.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok29 (by rfl) (by rfl))⟩,
  ⟨9119, .support (SupportBatch32.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok30 (by rfl) (by rfl))⟩,
  ⟨9120, .support (SupportBatch32.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok30 (by rfl) (by rfl))⟩,
  ⟨9121, .support (SupportBatch32.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok30 (by rfl) (by rfl))⟩,
  ⟨9122, .support (SupportBatch32.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok30 (by rfl) (by rfl))⟩,
  ⟨9124, .support (SupportBatch32.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok31 (by rfl) (by rfl))⟩,
  ⟨9125, .support (SupportBatch32.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok31 (by rfl) (by rfl))⟩,
  ⟨9126, .support (SupportBatch32.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok31 (by rfl) (by rfl))⟩,
  ⟨9127, .support (SupportBatch32.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok31 (by rfl) (by rfl))⟩,
  ⟨9128, .support (SupportBatch32.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok32 (by rfl) (by rfl))⟩,
  ⟨9129, .support (SupportBatch32.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok32 (by rfl) (by rfl))⟩,
  ⟨9130, .support (SupportBatch32.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok32 (by rfl) (by rfl))⟩,
  ⟨9131, .positive (stress1Chunk_sound StressBatch2.ok5 9131 (by decide))⟩,
  ⟨9132, .support (SupportBatch32.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok32 (by rfl) (by rfl))⟩,
  ⟨9133, .support (SupportBatch32.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok33 (by rfl) (by rfl))⟩,
  ⟨9134, .support (SupportBatch32.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok33 (by rfl) (by rfl))⟩,
  ⟨9136, .support (SupportBatch32.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok33 (by rfl) (by rfl))⟩,
  ⟨9137, .support (SupportBatch32.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok33 (by rfl) (by rfl))⟩,
  ⟨9138, .support (SupportBatch32.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok34 (by rfl) (by rfl))⟩,
  ⟨9139, .support (SupportBatch32.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok34 (by rfl) (by rfl))⟩,
  ⟨9140, .support (SupportBatch32.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok34 (by rfl) (by rfl))⟩,
  ⟨9141, .support (SupportBatch32.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok34 (by rfl) (by rfl))⟩,
  ⟨9142, .support (SupportBatch32.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok35 (by rfl) (by rfl))⟩,
  ⟨9143, .support (SupportBatch32.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok35 (by rfl) (by rfl))⟩,
  ⟨9144, .support (SupportBatch32.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok35 (by rfl) (by rfl))⟩,
  ⟨9145, .support (SupportBatch32.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok35 (by rfl) (by rfl))⟩,
  ⟨9146, .support (SupportBatch32.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok36 (by rfl) (by rfl))⟩,
  ⟨9147, .support (SupportBatch32.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok36 (by rfl) (by rfl))⟩,
  ⟨9148, .support (SupportBatch32.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok36 (by rfl) (by rfl))⟩,
  ⟨9149, .support (SupportBatch32.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok36 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block140.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block140.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes140
