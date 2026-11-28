module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block342
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch69

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes342
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19239, .support (SupportBatch69.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok0 (by rfl) (by rfl))⟩,
  ⟨19241, .support (SupportBatch69.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok0 (by rfl) (by rfl))⟩,
  ⟨19242, .support (SupportBatch69.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok0 (by rfl) (by rfl))⟩,
  ⟨19243, .support (SupportBatch69.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok1 (by rfl) (by rfl))⟩,
  ⟨19245, .support (SupportBatch69.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok1 (by rfl) (by rfl))⟩,
  ⟨19246, .support (SupportBatch69.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok1 (by rfl) (by rfl))⟩,
  ⟨19247, .support (SupportBatch69.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok1 (by rfl) (by rfl))⟩,
  ⟨19248, .support (SupportBatch69.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok2 (by rfl) (by rfl))⟩,
  ⟨19249, .support (SupportBatch69.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok2 (by rfl) (by rfl))⟩,
  ⟨19250, .support (SupportBatch69.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok2 (by rfl) (by rfl))⟩,
  ⟨19251, .support (SupportBatch69.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok2 (by rfl) (by rfl))⟩,
  ⟨19252, .support (SupportBatch69.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok3 (by rfl) (by rfl))⟩,
  ⟨19254, .support (SupportBatch69.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok3 (by rfl) (by rfl))⟩,
  ⟨19256, .support (SupportBatch69.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok3 (by rfl) (by rfl))⟩,
  ⟨19257, .support (SupportBatch69.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok3 (by rfl) (by rfl))⟩,
  ⟨19258, .support (SupportBatch69.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok4 (by rfl) (by rfl))⟩,
  ⟨19259, .support (SupportBatch69.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok4 (by rfl) (by rfl))⟩,
  ⟨19261, .support (SupportBatch69.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok4 (by rfl) (by rfl))⟩,
  ⟨19262, .support (SupportBatch69.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok4 (by rfl) (by rfl))⟩,
  ⟨19263, .support (SupportBatch69.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok5 (by rfl) (by rfl))⟩,
  ⟨19264, .support (SupportBatch69.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok5 (by rfl) (by rfl))⟩,
  ⟨19270, .support (SupportBatch69.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block342.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block342.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes342
