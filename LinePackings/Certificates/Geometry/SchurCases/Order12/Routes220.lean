module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block220
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch47

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes220
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12686, .support (SupportBatch47.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok1 (by rfl) (by rfl))⟩,
  ⟨12687, .support (SupportBatch47.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok1 (by rfl) (by rfl))⟩,
  ⟨12688, .support (SupportBatch47.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok2 (by rfl) (by rfl))⟩,
  ⟨12689, .support (SupportBatch47.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok2 (by rfl) (by rfl))⟩,
  ⟨12690, .support (SupportBatch47.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok2 (by rfl) (by rfl))⟩,
  ⟨12691, .support (SupportBatch47.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok2 (by rfl) (by rfl))⟩,
  ⟨12692, .support (SupportBatch47.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok3 (by rfl) (by rfl))⟩,
  ⟨12694, .support (SupportBatch47.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok3 (by rfl) (by rfl))⟩,
  ⟨12695, .support (SupportBatch47.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok3 (by rfl) (by rfl))⟩,
  ⟨12696, .support (SupportBatch47.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok3 (by rfl) (by rfl))⟩,
  ⟨12698, .support (SupportBatch47.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok4 (by rfl) (by rfl))⟩,
  ⟨12699, .support (SupportBatch47.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok4 (by rfl) (by rfl))⟩,
  ⟨12700, .support (SupportBatch47.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok4 (by rfl) (by rfl))⟩,
  ⟨12702, .support (SupportBatch47.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok4 (by rfl) (by rfl))⟩,
  ⟨12703, .support (SupportBatch47.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok5 (by rfl) (by rfl))⟩,
  ⟨12705, .support (SupportBatch47.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok5 (by rfl) (by rfl))⟩,
  ⟨12707, .support (SupportBatch47.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok5 (by rfl) (by rfl))⟩,
  ⟨12710, .support (SupportBatch47.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok5 (by rfl) (by rfl))⟩,
  ⟨12711, .support (SupportBatch47.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok6 (by rfl) (by rfl))⟩,
  ⟨12721, .support (SupportBatch47.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok8 (by rfl) (by rfl))⟩,
  ⟨12726, .support (SupportBatch47.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok8 (by rfl) (by rfl))⟩,
  ⟨12730, .support (SupportBatch47.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok8 (by rfl) (by rfl))⟩,
  ⟨12732, .support (SupportBatch47.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok8 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block220.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block220.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes220
