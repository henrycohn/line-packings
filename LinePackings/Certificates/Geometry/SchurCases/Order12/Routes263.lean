module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block263
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch55

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes263
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15348, .support (SupportBatch55.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok17 (by rfl) (by rfl))⟩,
  ⟨15349, .support (SupportBatch55.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok18 (by rfl) (by rfl))⟩,
  ⟨15351, .support (SupportBatch55.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok18 (by rfl) (by rfl))⟩,
  ⟨15352, .support (SupportBatch55.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok18 (by rfl) (by rfl))⟩,
  ⟨15353, .support (SupportBatch55.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok19 (by rfl) (by rfl))⟩,
  ⟨15355, .support (SupportBatch55.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok19 (by rfl) (by rfl))⟩,
  ⟨15356, .support (SupportBatch55.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok19 (by rfl) (by rfl))⟩,
  ⟨15357, .support (SupportBatch55.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok19 (by rfl) (by rfl))⟩,
  ⟨15358, .support (SupportBatch55.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok20 (by rfl) (by rfl))⟩,
  ⟨15359, .support (SupportBatch55.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok20 (by rfl) (by rfl))⟩,
  ⟨15360, .support (SupportBatch55.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok20 (by rfl) (by rfl))⟩,
  ⟨15361, .support (SupportBatch55.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok20 (by rfl) (by rfl))⟩,
  ⟨15362, .support (SupportBatch55.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok21 (by rfl) (by rfl))⟩,
  ⟨15363, .support (SupportBatch55.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok21 (by rfl) (by rfl))⟩,
  ⟨15364, .support (SupportBatch55.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok21 (by rfl) (by rfl))⟩,
  ⟨15365, .support (SupportBatch55.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok21 (by rfl) (by rfl))⟩,
  ⟨15366, .support (SupportBatch55.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok22 (by rfl) (by rfl))⟩,
  ⟨15368, .support (SupportBatch55.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok22 (by rfl) (by rfl))⟩,
  ⟨15369, .support (SupportBatch55.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok22 (by rfl) (by rfl))⟩,
  ⟨15370, .support (SupportBatch55.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok22 (by rfl) (by rfl))⟩,
  ⟨15371, .support (SupportBatch55.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok23 (by rfl) (by rfl))⟩,
  ⟨15372, .support (SupportBatch55.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok23 (by rfl) (by rfl))⟩,
  ⟨15373, .support (SupportBatch55.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok23 (by rfl) (by rfl))⟩,
  ⟨15374, .support (SupportBatch55.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok23 (by rfl) (by rfl))⟩,
  ⟨15375, .support (SupportBatch55.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok24 (by rfl) (by rfl))⟩,
  ⟨15376, .support (SupportBatch55.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok24 (by rfl) (by rfl))⟩,
  ⟨15378, .support (SupportBatch55.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok24 (by rfl) (by rfl))⟩,
  ⟨15379, .support (SupportBatch55.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok24 (by rfl) (by rfl))⟩,
  ⟨15380, .support (SupportBatch55.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok25 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block263.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block263.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes263
