module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block232
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch49

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes232
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨13147, .support (SupportBatch49.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok0 (by rfl) (by rfl))⟩,
  ⟨13148, .support (SupportBatch49.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok0 (by rfl) (by rfl))⟩,
  ⟨13149, .support (SupportBatch49.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok0 (by rfl) (by rfl))⟩,
  ⟨13150, .support (SupportBatch49.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok0 (by rfl) (by rfl))⟩,
  ⟨13151, .support (SupportBatch49.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok1 (by rfl) (by rfl))⟩,
  ⟨13152, .support (SupportBatch49.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok1 (by rfl) (by rfl))⟩,
  ⟨13153, .support (SupportBatch49.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok1 (by rfl) (by rfl))⟩,
  ⟨13154, .support (SupportBatch49.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok1 (by rfl) (by rfl))⟩,
  ⟨13163, .support (SupportBatch49.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok2 (by rfl) (by rfl))⟩,
  ⟨13170, .support (SupportBatch49.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok3 (by rfl) (by rfl))⟩,
  ⟨13181, .support (SupportBatch49.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok5 (by rfl) (by rfl))⟩,
  ⟨13182, .support (SupportBatch49.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok5 (by rfl) (by rfl))⟩,
  ⟨13183, .support (SupportBatch49.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok5 (by rfl) (by rfl))⟩,
  ⟨13185, .support (SupportBatch49.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok6 (by rfl) (by rfl))⟩,
  ⟨13188, .support (SupportBatch49.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok6 (by rfl) (by rfl))⟩,
  ⟨13194, .support (SupportBatch49.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok6 (by rfl) (by rfl))⟩,
  ⟨13195, .support (SupportBatch49.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok6 (by rfl) (by rfl))⟩,
  ⟨13197, .support (SupportBatch49.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok7 (by rfl) (by rfl))⟩,
  ⟨13199, .support (SupportBatch49.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok7 (by rfl) (by rfl))⟩,
  ⟨13200, .support (SupportBatch49.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block232.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block232.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes232
