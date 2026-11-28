module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block407
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch80

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes407
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨22777, .support (SupportBatch80.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok1 (by rfl) (by rfl))⟩,
  ⟨22779, .support (SupportBatch80.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok1 (by rfl) (by rfl))⟩,
  ⟨22811, .support (SupportBatch80.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok1 (by rfl) (by rfl))⟩,
  ⟨22813, .support (SupportBatch80.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok1 (by rfl) (by rfl))⟩,
  ⟨22815, .support (SupportBatch80.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok2 (by rfl) (by rfl))⟩,
  ⟨22819, .support (SupportBatch80.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok2 (by rfl) (by rfl))⟩,
  ⟨22820, .support (SupportBatch80.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok2 (by rfl) (by rfl))⟩,
  ⟨22823, .support (SupportBatch80.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok3 (by rfl) (by rfl))⟩,
  ⟨22825, .support (SupportBatch80.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok3 (by rfl) (by rfl))⟩,
  ⟨22826, .support (SupportBatch80.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok3 (by rfl) (by rfl))⟩,
  ⟨22832, .support (SupportBatch80.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok4 (by rfl) (by rfl))⟩,
  ⟨22847, .support (SupportBatch80.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok5 (by rfl) (by rfl))⟩,
  ⟨22890, .support (SupportBatch80.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok6 (by rfl) (by rfl))⟩,
  ⟨22896, .support (SupportBatch80.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok6 (by rfl) (by rfl))⟩,
  ⟨22917, .support (SupportBatch80.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok6 (by rfl) (by rfl))⟩,
  ⟨22918, .support (SupportBatch80.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block407.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block407.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes407
