module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block261
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch55

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes261
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15230, .support (SupportBatch55.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok2 (by rfl) (by rfl))⟩,
  ⟨15231, .support (SupportBatch55.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok3 (by rfl) (by rfl))⟩,
  ⟨15233, .support (SupportBatch55.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok3 (by rfl) (by rfl))⟩,
  ⟨15237, .support (SupportBatch55.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok3 (by rfl) (by rfl))⟩,
  ⟨15241, .support (SupportBatch55.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok3 (by rfl) (by rfl))⟩,
  ⟨15243, .support (SupportBatch55.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok4 (by rfl) (by rfl))⟩,
  ⟨15249, .support (SupportBatch55.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok4 (by rfl) (by rfl))⟩,
  ⟨15252, .support (SupportBatch55.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok4 (by rfl) (by rfl))⟩,
  ⟨15264, .support (SupportBatch55.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok5 (by rfl) (by rfl))⟩,
  ⟨15265, .support (SupportBatch55.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok5 (by rfl) (by rfl))⟩,
  ⟨15266, .support (SupportBatch55.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok5 (by rfl) (by rfl))⟩,
  ⟨15268, .support (SupportBatch55.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok5 (by rfl) (by rfl))⟩,
  ⟨15270, .support (SupportBatch55.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok6 (by rfl) (by rfl))⟩,
  ⟨15275, .support (SupportBatch55.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok6 (by rfl) (by rfl))⟩,
  ⟨15276, .support (SupportBatch55.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok6 (by rfl) (by rfl))⟩,
  ⟨15282, .support (SupportBatch55.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok6 (by rfl) (by rfl))⟩,
  ⟨15283, .support (SupportBatch55.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok7 (by rfl) (by rfl))⟩,
  ⟨15284, .support (SupportBatch55.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok7 (by rfl) (by rfl))⟩,
  ⟨15285, .support (SupportBatch55.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok7 (by rfl) (by rfl))⟩,
  ⟨15286, .support (SupportBatch55.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok7 (by rfl) (by rfl))⟩,
  ⟨15288, .support (SupportBatch55.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok8 (by rfl) (by rfl))⟩,
  ⟨15289, .support (SupportBatch55.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok8 (by rfl) (by rfl))⟩,
  ⟨15290, .support (SupportBatch55.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok8 (by rfl) (by rfl))⟩,
  ⟨15292, .support (SupportBatch55.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok8 (by rfl) (by rfl))⟩,
  ⟨15293, .support (SupportBatch55.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok9 (by rfl) (by rfl))⟩,
  ⟨15295, .support (SupportBatch55.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok9 (by rfl) (by rfl))⟩,
  ⟨15297, .support (SupportBatch55.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok9 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block261.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block261.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes261
