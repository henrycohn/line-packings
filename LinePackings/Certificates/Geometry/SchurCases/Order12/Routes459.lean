module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block459
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch90
public import LinePackings.Certificates.Cases.Order12.SupportBatch91

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes459
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨28055, .support (SupportBatch90.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch90.ok39 (by rfl) (by rfl))⟩,
  ⟨28065, .support (SupportBatch90.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch90.ok39 (by rfl) (by rfl))⟩,
  ⟨28072, .support (SupportBatch90.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch90.ok39 (by rfl) (by rfl))⟩,
  ⟨28075, .support (SupportBatch90.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch90.ok40 (by rfl) (by rfl))⟩,
  ⟨28078, .support (SupportBatch90.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch90.ok40 (by rfl) (by rfl))⟩,
  ⟨28088, .support (SupportBatch90.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch90.ok40 (by rfl) (by rfl))⟩,
  ⟨28115, .support (SupportBatch90.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch90.ok40 (by rfl) (by rfl))⟩,
  ⟨28117, .support (SupportBatch91.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok0 (by rfl) (by rfl))⟩,
  ⟨28126, .support (SupportBatch91.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok0 (by rfl) (by rfl))⟩,
  ⟨28128, .support (SupportBatch91.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok0 (by rfl) (by rfl))⟩,
  ⟨28129, .support (SupportBatch91.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok0 (by rfl) (by rfl))⟩,
  ⟨28135, .support (SupportBatch91.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok1 (by rfl) (by rfl))⟩,
  ⟨28143, .support (SupportBatch91.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok1 (by rfl) (by rfl))⟩,
  ⟨28158, .support (SupportBatch91.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok1 (by rfl) (by rfl))⟩,
  ⟨28163, .support (SupportBatch91.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok1 (by rfl) (by rfl))⟩,
  ⟨28167, .support (SupportBatch91.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok2 (by rfl) (by rfl))⟩,
  ⟨28173, .support (SupportBatch91.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok2 (by rfl) (by rfl))⟩,
  ⟨28190, .support (SupportBatch91.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok2 (by rfl) (by rfl))⟩,
  ⟨28194, .support (SupportBatch91.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok3 (by rfl) (by rfl))⟩,
  ⟨28196, .support (SupportBatch91.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok3 (by rfl) (by rfl))⟩,
  ⟨28227, .support (SupportBatch91.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok4 (by rfl) (by rfl))⟩,
  ⟨28244, .support (SupportBatch91.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok5 (by rfl) (by rfl))⟩,
  ⟨28288, .support (SupportBatch91.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok6 (by rfl) (by rfl))⟩,
  ⟨28295, .support (SupportBatch91.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok7 (by rfl) (by rfl))⟩,
  ⟨28344, .support (SupportBatch91.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok8 (by rfl) (by rfl))⟩,
  ⟨28346, .support (SupportBatch91.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok8 (by rfl) (by rfl))⟩,
  ⟨28352, .support (SupportBatch91.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok9 (by rfl) (by rfl))⟩,
  ⟨28353, .support (SupportBatch91.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok9 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block459.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block459.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes459
