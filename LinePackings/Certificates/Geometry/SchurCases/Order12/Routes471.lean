module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block471
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch3
public import LinePackings.Certificates.Cases.Order12.SupportBatch93
public import LinePackings.Certificates.Cases.Order12.SupportBatch94

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes471
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨30432, .support (SupportBatch93.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok33 (by rfl) (by rfl))⟩,
  ⟨30437, .support (SupportBatch93.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch93.ok33 (by rfl) (by rfl))⟩,
  ⟨30440, .support (SupportBatch93.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok33 (by rfl) (by rfl))⟩,
  ⟨30451, .support (SupportBatch93.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok34 (by rfl) (by rfl))⟩,
  ⟨30482, .support (SupportBatch93.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok35 (by rfl) (by rfl))⟩,
  ⟨30494, .support (SupportBatch94.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch94.ok0 (by rfl) (by rfl))⟩,
  ⟨30506, .support (SupportBatch94.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch94.ok2 (by rfl) (by rfl))⟩,
  ⟨30513, .support (SupportBatch94.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch94.ok2 (by rfl) (by rfl))⟩,
  ⟨30522, .support (SupportBatch94.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch94.ok2 (by rfl) (by rfl))⟩,
  ⟨30535, .support (SupportBatch94.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch94.ok2 (by rfl) (by rfl))⟩,
  ⟨30542, .support (SupportBatch94.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch94.ok3 (by rfl) (by rfl))⟩,
  ⟨30592, .support (SupportBatch94.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch94.ok4 (by rfl) (by rfl))⟩,
  ⟨30856, .positive (stress1Chunk_sound StressBatch3.ok0 30856 (by decide))⟩,
  ⟨30857, .positive (stress1Chunk_sound StressBatch3.ok0 30857 (by decide))⟩,
  ⟨30858, .positive (stress1Chunk_sound StressBatch3.ok0 30858 (by decide))⟩,
  ⟨30859, .support (SupportBatch94.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch94.ok8 (by rfl) (by rfl))⟩,
  ⟨30860, .positive (stress1Chunk_sound StressBatch3.ok0 30860 (by decide))⟩]

theorem accepted : ∀ r ∈ Block471.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block471.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes471
