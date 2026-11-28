module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block327
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch66

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes327
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18676, .support (SupportBatch66.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok13 (by rfl) (by rfl))⟩,
  ⟨18677, .support (SupportBatch66.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok13 (by rfl) (by rfl))⟩,
  ⟨18680, .support (SupportBatch66.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok14 (by rfl) (by rfl))⟩,
  ⟨18681, .support (SupportBatch66.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok14 (by rfl) (by rfl))⟩,
  ⟨18683, .support (SupportBatch66.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok15 (by rfl) (by rfl))⟩,
  ⟨18685, .support (SupportBatch66.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok15 (by rfl) (by rfl))⟩,
  ⟨18686, .support (SupportBatch66.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok15 (by rfl) (by rfl))⟩,
  ⟨18689, .support (SupportBatch66.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok16 (by rfl) (by rfl))⟩,
  ⟨18690, .support (SupportBatch66.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok16 (by rfl) (by rfl))⟩,
  ⟨18692, .support (SupportBatch66.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok16 (by rfl) (by rfl))⟩,
  ⟨18697, .support (SupportBatch66.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok16 (by rfl) (by rfl))⟩,
  ⟨18699, .support (SupportBatch66.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok17 (by rfl) (by rfl))⟩,
  ⟨18700, .support (SupportBatch66.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok17 (by rfl) (by rfl))⟩,
  ⟨18703, .support (SupportBatch66.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok17 (by rfl) (by rfl))⟩,
  ⟨18714, .support (SupportBatch66.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block327.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block327.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes327
