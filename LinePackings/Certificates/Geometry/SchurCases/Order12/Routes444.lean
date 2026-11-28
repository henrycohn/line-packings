module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block444
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch87

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes444
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨26791, .support (SupportBatch87.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok25 (by rfl) (by rfl))⟩,
  ⟨26792, .support (SupportBatch87.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok25 (by rfl) (by rfl))⟩,
  ⟨26796, .support (SupportBatch87.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok25 (by rfl) (by rfl))⟩,
  ⟨26802, .support (SupportBatch87.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok26 (by rfl) (by rfl))⟩,
  ⟨26803, .support (SupportBatch87.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok26 (by rfl) (by rfl))⟩,
  ⟨26805, .support (SupportBatch87.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok26 (by rfl) (by rfl))⟩,
  ⟨26806, .support (SupportBatch87.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok26 (by rfl) (by rfl))⟩,
  ⟨26812, .support (SupportBatch87.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok27 (by rfl) (by rfl))⟩,
  ⟨26813, .support (SupportBatch87.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok27 (by rfl) (by rfl))⟩,
  ⟨26814, .support (SupportBatch87.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok27 (by rfl) (by rfl))⟩,
  ⟨26815, .support (SupportBatch87.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok28 (by rfl) (by rfl))⟩,
  ⟨26817, .support (SupportBatch87.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok28 (by rfl) (by rfl))⟩,
  ⟨26818, .support (SupportBatch87.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok28 (by rfl) (by rfl))⟩,
  ⟨26819, .support (SupportBatch87.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok28 (by rfl) (by rfl))⟩,
  ⟨26820, .support (SupportBatch87.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok29 (by rfl) (by rfl))⟩,
  ⟨26822, .support (SupportBatch87.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok29 (by rfl) (by rfl))⟩,
  ⟨26823, .support (SupportBatch87.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok29 (by rfl) (by rfl))⟩,
  ⟨26824, .support (SupportBatch87.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok29 (by rfl) (by rfl))⟩,
  ⟨26825, .support (SupportBatch87.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok30 (by rfl) (by rfl))⟩,
  ⟨26827, .support (SupportBatch87.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok30 (by rfl) (by rfl))⟩,
  ⟨26828, .support (SupportBatch87.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok30 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block444.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block444.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes444
