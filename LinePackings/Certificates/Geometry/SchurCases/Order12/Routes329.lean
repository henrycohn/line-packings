module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block329
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch66

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes329
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18778, .support (SupportBatch66.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok27 (by rfl) (by rfl))⟩,
  ⟨18779, .support (SupportBatch66.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok27 (by rfl) (by rfl))⟩,
  ⟨18781, .support (SupportBatch66.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok27 (by rfl) (by rfl))⟩,
  ⟨18782, .support (SupportBatch66.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok28 (by rfl) (by rfl))⟩,
  ⟨18783, .support (SupportBatch66.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok28 (by rfl) (by rfl))⟩,
  ⟨18784, .support (SupportBatch66.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok28 (by rfl) (by rfl))⟩,
  ⟨18786, .support (SupportBatch66.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok29 (by rfl) (by rfl))⟩,
  ⟨18787, .support (SupportBatch66.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok29 (by rfl) (by rfl))⟩,
  ⟨18789, .support (SupportBatch66.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok29 (by rfl) (by rfl))⟩,
  ⟨18790, .support (SupportBatch66.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok30 (by rfl) (by rfl))⟩,
  ⟨18792, .support (SupportBatch66.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok30 (by rfl) (by rfl))⟩,
  ⟨18795, .support (SupportBatch66.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok30 (by rfl) (by rfl))⟩,
  ⟨18796, .support (SupportBatch66.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok31 (by rfl) (by rfl))⟩,
  ⟨18797, .support (SupportBatch66.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok31 (by rfl) (by rfl))⟩,
  ⟨18798, .support (SupportBatch66.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok31 (by rfl) (by rfl))⟩,
  ⟨18800, .support (SupportBatch66.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok31 (by rfl) (by rfl))⟩,
  ⟨18801, .support (SupportBatch66.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok32 (by rfl) (by rfl))⟩,
  ⟨18802, .support (SupportBatch66.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok32 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block329.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block329.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes329
