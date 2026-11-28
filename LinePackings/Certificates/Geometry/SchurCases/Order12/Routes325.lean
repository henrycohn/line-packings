module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block325
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch66

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes325
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18595, .support (SupportBatch66.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok3 (by rfl) (by rfl))⟩,
  ⟨18597, .support (SupportBatch66.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok3 (by rfl) (by rfl))⟩,
  ⟨18599, .support (SupportBatch66.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok4 (by rfl) (by rfl))⟩,
  ⟨18600, .support (SupportBatch66.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok4 (by rfl) (by rfl))⟩,
  ⟨18601, .support (SupportBatch66.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok4 (by rfl) (by rfl))⟩,
  ⟨18602, .support (SupportBatch66.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok4 (by rfl) (by rfl))⟩,
  ⟨18604, .support (SupportBatch66.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok5 (by rfl) (by rfl))⟩,
  ⟨18605, .support (SupportBatch66.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok5 (by rfl) (by rfl))⟩,
  ⟨18607, .support (SupportBatch66.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok5 (by rfl) (by rfl))⟩,
  ⟨18608, .support (SupportBatch66.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok5 (by rfl) (by rfl))⟩,
  ⟨18610, .support (SupportBatch66.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok6 (by rfl) (by rfl))⟩,
  ⟨18615, .support (SupportBatch66.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok6 (by rfl) (by rfl))⟩,
  ⟨18622, .support (SupportBatch66.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok6 (by rfl) (by rfl))⟩,
  ⟨18628, .support (SupportBatch66.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block325.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block325.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes325
