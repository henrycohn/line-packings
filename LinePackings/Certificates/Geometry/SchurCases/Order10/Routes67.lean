module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block67
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch7

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes67
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨6084, .support (SupportBatch7.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok30 (by rfl) (by rfl))⟩,
  ⟨6090, .support (SupportBatch7.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok30 (by rfl) (by rfl))⟩,
  ⟨6091, .support (SupportBatch7.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok30 (by rfl) (by rfl))⟩,
  ⟨6109, .support (SupportBatch7.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok30 (by rfl) (by rfl))⟩,
  ⟨6139, .support (SupportBatch7.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok31 (by rfl) (by rfl))⟩,
  ⟨6144, .support (SupportBatch7.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok31 (by rfl) (by rfl))⟩,
  ⟨6147, .support (SupportBatch7.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok31 (by rfl) (by rfl))⟩,
  ⟨6172, .support (SupportBatch7.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok31 (by rfl) (by rfl))⟩,
  ⟨6175, .support (SupportBatch7.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok32 (by rfl) (by rfl))⟩,
  ⟨6179, .support (SupportBatch7.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok32 (by rfl) (by rfl))⟩,
  ⟨6192, .support (SupportBatch7.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok32 (by rfl) (by rfl))⟩,
  ⟨6207, .support (SupportBatch7.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok32 (by rfl) (by rfl))⟩,
  ⟨6220, .support (SupportBatch7.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok33 (by rfl) (by rfl))⟩,
  ⟨6292, .support (SupportBatch7.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok33 (by rfl) (by rfl))⟩,
  ⟨6348, .support (SupportBatch7.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok33 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block67.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block67.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes67
