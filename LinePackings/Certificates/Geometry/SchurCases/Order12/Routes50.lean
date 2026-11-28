module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block50
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch13

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes50
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨3764, .support (SupportBatch13.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok1 (by rfl) (by rfl))⟩,
  ⟨3765, .support (SupportBatch13.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok1 (by rfl) (by rfl))⟩,
  ⟨3768, .support (SupportBatch13.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok2 (by rfl) (by rfl))⟩,
  ⟨3769, .support (SupportBatch13.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok2 (by rfl) (by rfl))⟩,
  ⟨3770, .support (SupportBatch13.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok2 (by rfl) (by rfl))⟩,
  ⟨3771, .support (SupportBatch13.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok2 (by rfl) (by rfl))⟩,
  ⟨3772, .support (SupportBatch13.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok3 (by rfl) (by rfl))⟩,
  ⟨3773, .support (SupportBatch13.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok3 (by rfl) (by rfl))⟩,
  ⟨3774, .support (SupportBatch13.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok3 (by rfl) (by rfl))⟩,
  ⟨3775, .support (SupportBatch13.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok3 (by rfl) (by rfl))⟩,
  ⟨3776, .support (SupportBatch13.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok4 (by rfl) (by rfl))⟩,
  ⟨3777, .support (SupportBatch13.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok4 (by rfl) (by rfl))⟩,
  ⟨3779, .support (SupportBatch13.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok4 (by rfl) (by rfl))⟩,
  ⟨3780, .support (SupportBatch13.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok4 (by rfl) (by rfl))⟩,
  ⟨3781, .support (SupportBatch13.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok5 (by rfl) (by rfl))⟩,
  ⟨3782, .support (SupportBatch13.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok5 (by rfl) (by rfl))⟩,
  ⟨3783, .support (SupportBatch13.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok5 (by rfl) (by rfl))⟩,
  ⟨3784, .support (SupportBatch13.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok5 (by rfl) (by rfl))⟩,
  ⟨3785, .support (SupportBatch13.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok6 (by rfl) (by rfl))⟩,
  ⟨3786, .support (SupportBatch13.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok6 (by rfl) (by rfl))⟩,
  ⟨3787, .support (SupportBatch13.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok6 (by rfl) (by rfl))⟩,
  ⟨3790, .support (SupportBatch13.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok6 (by rfl) (by rfl))⟩,
  ⟨3791, .support (SupportBatch13.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok7 (by rfl) (by rfl))⟩,
  ⟨3792, .support (SupportBatch13.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok7 (by rfl) (by rfl))⟩,
  ⟨3793, .support (SupportBatch13.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block50.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block50.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes50
