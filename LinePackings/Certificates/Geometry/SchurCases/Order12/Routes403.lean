module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block403
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch79

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes403
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨22481, .support (SupportBatch79.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch79.ok0 (by rfl) (by rfl))⟩,
  ⟨22482, .support (SupportBatch79.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch79.ok1 (by rfl) (by rfl))⟩,
  ⟨22484, .support (SupportBatch79.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch79.ok1 (by rfl) (by rfl))⟩,
  ⟨22485, .support (SupportBatch79.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch79.ok1 (by rfl) (by rfl))⟩,
  ⟨22486, .support (SupportBatch79.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch79.ok1 (by rfl) (by rfl))⟩,
  ⟨22487, .support (SupportBatch79.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch79.ok2 (by rfl) (by rfl))⟩,
  ⟨22489, .support (SupportBatch79.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch79.ok2 (by rfl) (by rfl))⟩,
  ⟨22491, .support (SupportBatch79.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch79.ok2 (by rfl) (by rfl))⟩,
  ⟨22492, .support (SupportBatch79.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch79.ok2 (by rfl) (by rfl))⟩,
  ⟨22494, .support (SupportBatch79.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch79.ok3 (by rfl) (by rfl))⟩,
  ⟨22495, .support (SupportBatch79.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch79.ok3 (by rfl) (by rfl))⟩,
  ⟨22496, .support (SupportBatch79.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch79.ok3 (by rfl) (by rfl))⟩,
  ⟨22498, .support (SupportBatch79.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch79.ok3 (by rfl) (by rfl))⟩,
  ⟨22507, .support (SupportBatch79.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch79.ok4 (by rfl) (by rfl))⟩,
  ⟨22509, .support (SupportBatch79.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch79.ok4 (by rfl) (by rfl))⟩,
  ⟨22510, .support (SupportBatch79.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch79.ok4 (by rfl) (by rfl))⟩,
  ⟨22537, .support (SupportBatch79.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch79.ok7 (by rfl) (by rfl))⟩,
  ⟨22539, .support (SupportBatch79.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch79.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block403.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block403.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes403
