module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block249
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch52

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes249
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨14351, .support (SupportBatch52.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok24 (by rfl) (by rfl))⟩,
  ⟨14352, .support (SupportBatch52.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok24 (by rfl) (by rfl))⟩,
  ⟨14354, .support (SupportBatch52.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok24 (by rfl) (by rfl))⟩,
  ⟨14357, .support (SupportBatch52.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok25 (by rfl) (by rfl))⟩,
  ⟨14358, .support (SupportBatch52.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok25 (by rfl) (by rfl))⟩,
  ⟨14359, .support (SupportBatch52.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok25 (by rfl) (by rfl))⟩,
  ⟨14360, .support (SupportBatch52.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok26 (by rfl) (by rfl))⟩,
  ⟨14361, .support (SupportBatch52.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok26 (by rfl) (by rfl))⟩,
  ⟨14364, .support (SupportBatch52.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok26 (by rfl) (by rfl))⟩,
  ⟨14366, .support (SupportBatch52.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok27 (by rfl) (by rfl))⟩,
  ⟨14373, .support (SupportBatch52.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok27 (by rfl) (by rfl))⟩,
  ⟨14374, .support (SupportBatch52.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok28 (by rfl) (by rfl))⟩,
  ⟨14377, .support (SupportBatch52.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok28 (by rfl) (by rfl))⟩,
  ⟨14378, .support (SupportBatch52.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok28 (by rfl) (by rfl))⟩,
  ⟨14380, .support (SupportBatch52.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok29 (by rfl) (by rfl))⟩,
  ⟨14382, .support (SupportBatch52.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok29 (by rfl) (by rfl))⟩,
  ⟨14388, .support (SupportBatch52.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok29 (by rfl) (by rfl))⟩,
  ⟨14392, .support (SupportBatch52.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok30 (by rfl) (by rfl))⟩,
  ⟨14393, .support (SupportBatch52.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok30 (by rfl) (by rfl))⟩,
  ⟨14394, .support (SupportBatch52.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok30 (by rfl) (by rfl))⟩,
  ⟨14395, .support (SupportBatch52.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok30 (by rfl) (by rfl))⟩,
  ⟨14397, .support (SupportBatch52.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok31 (by rfl) (by rfl))⟩,
  ⟨14399, .support (SupportBatch52.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok31 (by rfl) (by rfl))⟩,
  ⟨14403, .support (SupportBatch52.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok31 (by rfl) (by rfl))⟩,
  ⟨14414, .support (SupportBatch52.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok32 (by rfl) (by rfl))⟩,
  ⟨14415, .support (SupportBatch52.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok32 (by rfl) (by rfl))⟩,
  ⟨14416, .support (SupportBatch52.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok32 (by rfl) (by rfl))⟩,
  ⟨14428, .support (SupportBatch52.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok33 (by rfl) (by rfl))⟩,
  ⟨14432, .support (SupportBatch52.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok33 (by rfl) (by rfl))⟩,
  ⟨14436, .support (SupportBatch52.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok34 (by rfl) (by rfl))⟩,
  ⟨14439, .support (SupportBatch52.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok34 (by rfl) (by rfl))⟩,
  ⟨14441, .support (SupportBatch52.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok34 (by rfl) (by rfl))⟩,
  ⟨14442, .support (SupportBatch52.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok34 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block249.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block249.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes249
