module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block211
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch45

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes211
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12326, .support (SupportBatch45.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok26 (by rfl) (by rfl))⟩,
  ⟨12327, .support (SupportBatch45.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok27 (by rfl) (by rfl))⟩,
  ⟨12328, .support (SupportBatch45.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok27 (by rfl) (by rfl))⟩,
  ⟨12329, .support (SupportBatch45.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok27 (by rfl) (by rfl))⟩,
  ⟨12330, .support (SupportBatch45.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok27 (by rfl) (by rfl))⟩,
  ⟨12331, .support (SupportBatch45.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok28 (by rfl) (by rfl))⟩,
  ⟨12332, .support (SupportBatch45.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok28 (by rfl) (by rfl))⟩,
  ⟨12334, .support (SupportBatch45.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok28 (by rfl) (by rfl))⟩,
  ⟨12335, .support (SupportBatch45.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok28 (by rfl) (by rfl))⟩,
  ⟨12336, .support (SupportBatch45.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok29 (by rfl) (by rfl))⟩,
  ⟨12337, .support (SupportBatch45.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok29 (by rfl) (by rfl))⟩,
  ⟨12338, .support (SupportBatch45.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok29 (by rfl) (by rfl))⟩,
  ⟨12339, .support (SupportBatch45.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok29 (by rfl) (by rfl))⟩,
  ⟨12340, .support (SupportBatch45.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok30 (by rfl) (by rfl))⟩,
  ⟨12341, .support (SupportBatch45.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok30 (by rfl) (by rfl))⟩,
  ⟨12342, .support (SupportBatch45.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok30 (by rfl) (by rfl))⟩,
  ⟨12344, .support (SupportBatch45.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok30 (by rfl) (by rfl))⟩,
  ⟨12345, .support (SupportBatch45.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok31 (by rfl) (by rfl))⟩,
  ⟨12346, .support (SupportBatch45.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok31 (by rfl) (by rfl))⟩,
  ⟨12347, .support (SupportBatch45.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok31 (by rfl) (by rfl))⟩,
  ⟨12349, .support (SupportBatch45.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok31 (by rfl) (by rfl))⟩,
  ⟨12350, .support (SupportBatch45.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok32 (by rfl) (by rfl))⟩,
  ⟨12352, .support (SupportBatch45.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok32 (by rfl) (by rfl))⟩,
  ⟨12353, .support (SupportBatch45.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok32 (by rfl) (by rfl))⟩,
  ⟨12354, .support (SupportBatch45.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok32 (by rfl) (by rfl))⟩,
  ⟨12357, .support (SupportBatch45.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok33 (by rfl) (by rfl))⟩,
  ⟨12358, .support (SupportBatch45.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok33 (by rfl) (by rfl))⟩,
  ⟨12359, .support (SupportBatch45.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok33 (by rfl) (by rfl))⟩,
  ⟨12360, .support (SupportBatch45.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok33 (by rfl) (by rfl))⟩,
  ⟨12361, .support (SupportBatch45.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok34 (by rfl) (by rfl))⟩,
  ⟨12362, .support (SupportBatch45.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok34 (by rfl) (by rfl))⟩,
  ⟨12363, .support (SupportBatch45.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok34 (by rfl) (by rfl))⟩,
  ⟨12365, .support (SupportBatch45.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok34 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block211.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block211.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes211
