module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block438
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch86

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes438
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨26392, .support (SupportBatch86.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok26 (by rfl) (by rfl))⟩,
  ⟨26393, .support (SupportBatch86.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok26 (by rfl) (by rfl))⟩,
  ⟨26419, .support (SupportBatch86.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok29 (by rfl) (by rfl))⟩,
  ⟨26427, .support (SupportBatch86.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok29 (by rfl) (by rfl))⟩,
  ⟨26433, .support (SupportBatch86.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok29 (by rfl) (by rfl))⟩,
  ⟨26434, .support (SupportBatch86.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok30 (by rfl) (by rfl))⟩,
  ⟨26435, .support (SupportBatch86.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok30 (by rfl) (by rfl))⟩,
  ⟨26441, .support (SupportBatch86.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok30 (by rfl) (by rfl))⟩,
  ⟨26443, .support (SupportBatch86.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok30 (by rfl) (by rfl))⟩,
  ⟨26444, .support (SupportBatch86.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok31 (by rfl) (by rfl))⟩,
  ⟨26445, .support (SupportBatch86.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok31 (by rfl) (by rfl))⟩,
  ⟨26446, .support (SupportBatch86.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok31 (by rfl) (by rfl))⟩,
  ⟨26447, .support (SupportBatch86.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok31 (by rfl) (by rfl))⟩,
  ⟨26449, .support (SupportBatch86.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok32 (by rfl) (by rfl))⟩,
  ⟨26461, .support (SupportBatch86.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok32 (by rfl) (by rfl))⟩,
  ⟨26465, .support (SupportBatch86.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok32 (by rfl) (by rfl))⟩,
  ⟨26466, .support (SupportBatch86.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok32 (by rfl) (by rfl))⟩,
  ⟨26467, .support (SupportBatch86.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok33 (by rfl) (by rfl))⟩,
  ⟨26468, .support (SupportBatch86.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok33 (by rfl) (by rfl))⟩,
  ⟨26469, .support (SupportBatch86.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok33 (by rfl) (by rfl))⟩,
  ⟨26470, .support (SupportBatch86.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok33 (by rfl) (by rfl))⟩,
  ⟨26471, .support (SupportBatch86.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok34 (by rfl) (by rfl))⟩,
  ⟨26473, .support (SupportBatch86.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok34 (by rfl) (by rfl))⟩,
  ⟨26475, .support (SupportBatch86.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok34 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block438.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block438.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes438
