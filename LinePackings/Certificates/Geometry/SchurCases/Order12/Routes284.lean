module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block284
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch59

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes284
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨16702, .support (SupportBatch59.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok26 (by rfl) (by rfl))⟩,
  ⟨16704, .support (SupportBatch59.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok26 (by rfl) (by rfl))⟩,
  ⟨16706, .support (SupportBatch59.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok26 (by rfl) (by rfl))⟩,
  ⟨16708, .support (SupportBatch59.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok26 (by rfl) (by rfl))⟩,
  ⟨16710, .support (SupportBatch59.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok27 (by rfl) (by rfl))⟩,
  ⟨16712, .support (SupportBatch59.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok27 (by rfl) (by rfl))⟩,
  ⟨16713, .support (SupportBatch59.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok27 (by rfl) (by rfl))⟩,
  ⟨16715, .support (SupportBatch59.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok27 (by rfl) (by rfl))⟩,
  ⟨16716, .support (SupportBatch59.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok28 (by rfl) (by rfl))⟩,
  ⟨16719, .support (SupportBatch59.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok28 (by rfl) (by rfl))⟩,
  ⟨16720, .support (SupportBatch59.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok28 (by rfl) (by rfl))⟩,
  ⟨16729, .support (SupportBatch59.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok28 (by rfl) (by rfl))⟩,
  ⟨16736, .support (SupportBatch59.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok29 (by rfl) (by rfl))⟩,
  ⟨16737, .support (SupportBatch59.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok30 (by rfl) (by rfl))⟩,
  ⟨16738, .support (SupportBatch59.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok30 (by rfl) (by rfl))⟩,
  ⟨16739, .support (SupportBatch59.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok30 (by rfl) (by rfl))⟩,
  ⟨16742, .support (SupportBatch59.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok30 (by rfl) (by rfl))⟩,
  ⟨16754, .support (SupportBatch59.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok31 (by rfl) (by rfl))⟩,
  ⟨16757, .support (SupportBatch59.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok31 (by rfl) (by rfl))⟩,
  ⟨16779, .support (SupportBatch59.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok32 (by rfl) (by rfl))⟩,
  ⟨16780, .support (SupportBatch59.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok32 (by rfl) (by rfl))⟩,
  ⟨16783, .support (SupportBatch59.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok32 (by rfl) (by rfl))⟩,
  ⟨16807, .support (SupportBatch59.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok32 (by rfl) (by rfl))⟩,
  ⟨16811, .support (SupportBatch59.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok33 (by rfl) (by rfl))⟩,
  ⟨16813, .support (SupportBatch59.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok33 (by rfl) (by rfl))⟩,
  ⟨16814, .support (SupportBatch59.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok33 (by rfl) (by rfl))⟩,
  ⟨16815, .support (SupportBatch59.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok33 (by rfl) (by rfl))⟩,
  ⟨16827, .support (SupportBatch59.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok34 (by rfl) (by rfl))⟩,
  ⟨16843, .support (SupportBatch59.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok34 (by rfl) (by rfl))⟩,
  ⟨16857, .support (SupportBatch59.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok34 (by rfl) (by rfl))⟩,
  ⟨16868, .support (SupportBatch59.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok34 (by rfl) (by rfl))⟩,
  ⟨16870, .support (SupportBatch59.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok35 (by rfl) (by rfl))⟩,
  ⟨16875, .support (SupportBatch59.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok35 (by rfl) (by rfl))⟩,
  ⟨16878, .support (SupportBatch59.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok35 (by rfl) (by rfl))⟩,
  ⟨16879, .support (SupportBatch59.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok35 (by rfl) (by rfl))⟩,
  ⟨16887, .support (SupportBatch59.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok36 (by rfl) (by rfl))⟩,
  ⟨16890, .support (SupportBatch59.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok36 (by rfl) (by rfl))⟩,
  ⟨16898, .support (SupportBatch59.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok36 (by rfl) (by rfl))⟩,
  ⟨16900, .support (SupportBatch59.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok36 (by rfl) (by rfl))⟩,
  ⟨16901, .support (SupportBatch59.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok37 (by rfl) (by rfl))⟩,
  ⟨16903, .support (SupportBatch59.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok37 (by rfl) (by rfl))⟩,
  ⟨16904, .support (SupportBatch59.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok37 (by rfl) (by rfl))⟩,
  ⟨16905, .support (SupportBatch59.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok37 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block284.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block284.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes284
