module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block336
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch68

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes336
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19033, .support (SupportBatch68.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok2 (by rfl) (by rfl))⟩,
  ⟨19036, .support (SupportBatch68.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok3 (by rfl) (by rfl))⟩,
  ⟨19039, .support (SupportBatch68.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok3 (by rfl) (by rfl))⟩,
  ⟨19040, .support (SupportBatch68.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok4 (by rfl) (by rfl))⟩,
  ⟨19041, .support (SupportBatch68.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok4 (by rfl) (by rfl))⟩,
  ⟨19042, .support (SupportBatch68.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok4 (by rfl) (by rfl))⟩,
  ⟨19043, .support (SupportBatch68.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok4 (by rfl) (by rfl))⟩,
  ⟨19044, .support (SupportBatch68.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok5 (by rfl) (by rfl))⟩,
  ⟨19046, .support (SupportBatch68.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok5 (by rfl) (by rfl))⟩,
  ⟨19047, .support (SupportBatch68.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok5 (by rfl) (by rfl))⟩,
  ⟨19048, .support (SupportBatch68.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok6 (by rfl) (by rfl))⟩,
  ⟨19049, .support (SupportBatch68.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok6 (by rfl) (by rfl))⟩,
  ⟨19051, .support (SupportBatch68.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok6 (by rfl) (by rfl))⟩,
  ⟨19052, .support (SupportBatch68.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok6 (by rfl) (by rfl))⟩,
  ⟨19053, .support (SupportBatch68.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok7 (by rfl) (by rfl))⟩,
  ⟨19055, .support (SupportBatch68.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok7 (by rfl) (by rfl))⟩,
  ⟨19056, .support (SupportBatch68.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok7 (by rfl) (by rfl))⟩,
  ⟨19059, .support (SupportBatch68.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok7 (by rfl) (by rfl))⟩,
  ⟨19069, .support (SupportBatch68.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok8 (by rfl) (by rfl))⟩,
  ⟨19072, .support (SupportBatch68.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok8 (by rfl) (by rfl))⟩,
  ⟨19073, .support (SupportBatch68.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok9 (by rfl) (by rfl))⟩,
  ⟨19074, .support (SupportBatch68.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok9 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block336.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block336.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes336
