module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block391
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch76
public import LinePackings.Certificates.Cases.Order12.SupportBatch77

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes391
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨21808, .support (SupportBatch76.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok24 (by rfl) (by rfl))⟩,
  ⟨21810, .support (SupportBatch76.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok25 (by rfl) (by rfl))⟩,
  ⟨21822, .support (SupportBatch76.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok25 (by rfl) (by rfl))⟩,
  ⟨21826, .support (SupportBatch76.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok26 (by rfl) (by rfl))⟩,
  ⟨21836, .support (SupportBatch76.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok26 (by rfl) (by rfl))⟩,
  ⟨21843, .support (SupportBatch76.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok26 (by rfl) (by rfl))⟩,
  ⟨21845, .support (SupportBatch76.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok26 (by rfl) (by rfl))⟩,
  ⟨21849, .support (SupportBatch76.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok27 (by rfl) (by rfl))⟩,
  ⟨21850, .support (SupportBatch76.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok27 (by rfl) (by rfl))⟩,
  ⟨21851, .support (SupportBatch76.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok27 (by rfl) (by rfl))⟩,
  ⟨21860, .support (SupportBatch76.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok28 (by rfl) (by rfl))⟩,
  ⟨21861, .support (SupportBatch77.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch77.ok0 (by rfl) (by rfl))⟩,
  ⟨21862, .support (SupportBatch77.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch77.ok0 (by rfl) (by rfl))⟩,
  ⟨21912, .support (SupportBatch77.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch77.ok6 (by rfl) (by rfl))⟩,
  ⟨21922, .support (SupportBatch77.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch77.ok6 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block391.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block391.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes391
