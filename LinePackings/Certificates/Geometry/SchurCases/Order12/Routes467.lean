module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block467
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch92
public import LinePackings.Certificates.Cases.Order12.SupportBatch93

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes467
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨30186, .support (SupportBatch92.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok37 (by rfl) (by rfl))⟩,
  ⟨30187, .support (SupportBatch92.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok38 (by rfl) (by rfl))⟩,
  ⟨30188, .support (SupportBatch92.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok38 (by rfl) (by rfl))⟩,
  ⟨30189, .positive (stress1Chunk_sound StressBatch2.ok14 30189 (by decide))⟩,
  ⟨30190, .support (SupportBatch92.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok38 (by rfl) (by rfl))⟩,
  ⟨30191, .support (SupportBatch92.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok38 (by rfl) (by rfl))⟩,
  ⟨30193, .support (SupportBatch92.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok39 (by rfl) (by rfl))⟩,
  ⟨30194, .support (SupportBatch92.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok39 (by rfl) (by rfl))⟩,
  ⟨30197, .support (SupportBatch92.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok39 (by rfl) (by rfl))⟩,
  ⟨30198, .support (SupportBatch92.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok39 (by rfl) (by rfl))⟩,
  ⟨30199, .support (SupportBatch92.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok40 (by rfl) (by rfl))⟩,
  ⟨30200, .support (SupportBatch92.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok40 (by rfl) (by rfl))⟩,
  ⟨30202, .support (SupportBatch92.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok40 (by rfl) (by rfl))⟩,
  ⟨30207, .support (SupportBatch93.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok0 (by rfl) (by rfl))⟩,
  ⟨30209, .support (SupportBatch93.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok0 (by rfl) (by rfl))⟩,
  ⟨30210, .support (SupportBatch93.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch93.ok0 (by rfl) (by rfl))⟩,
  ⟨30213, .support (SupportBatch93.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch93.ok1 (by rfl) (by rfl))⟩,
  ⟨30214, .support (SupportBatch93.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok1 (by rfl) (by rfl))⟩,
  ⟨30216, .support (SupportBatch93.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch93.ok1 (by rfl) (by rfl))⟩,
  ⟨30217, .support (SupportBatch93.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok2 (by rfl) (by rfl))⟩,
  ⟨30218, .support (SupportBatch93.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch93.ok2 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block467.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block467.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes467
