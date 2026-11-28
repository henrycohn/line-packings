module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block324
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch65
public import LinePackings.Certificates.Cases.Order12.SupportBatch66

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes324
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18570, .support (SupportBatch65.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok27 (by rfl) (by rfl))⟩,
  ⟨18571, .support (SupportBatch66.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok0 (by rfl) (by rfl))⟩,
  ⟨18572, .support (SupportBatch66.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok0 (by rfl) (by rfl))⟩,
  ⟨18573, .support (SupportBatch66.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok0 (by rfl) (by rfl))⟩,
  ⟨18576, .support (SupportBatch66.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok0 (by rfl) (by rfl))⟩,
  ⟨18577, .support (SupportBatch66.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok1 (by rfl) (by rfl))⟩,
  ⟨18578, .support (SupportBatch66.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok1 (by rfl) (by rfl))⟩,
  ⟨18581, .support (SupportBatch66.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok1 (by rfl) (by rfl))⟩,
  ⟨18584, .support (SupportBatch66.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok2 (by rfl) (by rfl))⟩,
  ⟨18586, .support (SupportBatch66.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok2 (by rfl) (by rfl))⟩,
  ⟨18588, .support (SupportBatch66.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok2 (by rfl) (by rfl))⟩,
  ⟨18592, .support (SupportBatch66.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok3 (by rfl) (by rfl))⟩,
  ⟨18594, .support (SupportBatch66.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok3 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block324.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block324.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes324
