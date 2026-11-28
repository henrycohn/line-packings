module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block270
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch56

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes270
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15650, .support (SupportBatch56.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok23 (by rfl) (by rfl))⟩,
  ⟨15651, .support (SupportBatch56.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok23 (by rfl) (by rfl))⟩,
  ⟨15652, .support (SupportBatch56.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok23 (by rfl) (by rfl))⟩,
  ⟨15654, .support (SupportBatch56.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok24 (by rfl) (by rfl))⟩,
  ⟨15655, .support (SupportBatch56.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok24 (by rfl) (by rfl))⟩,
  ⟨15656, .support (SupportBatch56.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok24 (by rfl) (by rfl))⟩,
  ⟨15657, .support (SupportBatch56.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok24 (by rfl) (by rfl))⟩,
  ⟨15658, .support (SupportBatch56.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok25 (by rfl) (by rfl))⟩,
  ⟨15659, .support (SupportBatch56.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok25 (by rfl) (by rfl))⟩,
  ⟨15661, .support (SupportBatch56.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok25 (by rfl) (by rfl))⟩,
  ⟨15662, .support (SupportBatch56.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok25 (by rfl) (by rfl))⟩,
  ⟨15663, .support (SupportBatch56.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok26 (by rfl) (by rfl))⟩,
  ⟨15664, .support (SupportBatch56.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok26 (by rfl) (by rfl))⟩,
  ⟨15666, .support (SupportBatch56.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok26 (by rfl) (by rfl))⟩,
  ⟨15667, .support (SupportBatch56.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok26 (by rfl) (by rfl))⟩,
  ⟨15668, .support (SupportBatch56.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok27 (by rfl) (by rfl))⟩,
  ⟨15669, .support (SupportBatch56.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok27 (by rfl) (by rfl))⟩,
  ⟨15670, .support (SupportBatch56.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok27 (by rfl) (by rfl))⟩,
  ⟨15672, .support (SupportBatch56.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok27 (by rfl) (by rfl))⟩,
  ⟨15673, .support (SupportBatch56.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok28 (by rfl) (by rfl))⟩,
  ⟨15674, .support (SupportBatch56.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok28 (by rfl) (by rfl))⟩,
  ⟨15675, .support (SupportBatch56.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok28 (by rfl) (by rfl))⟩,
  ⟨15677, .support (SupportBatch56.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok28 (by rfl) (by rfl))⟩,
  ⟨15683, .support (SupportBatch56.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok29 (by rfl) (by rfl))⟩,
  ⟨15685, .support (SupportBatch56.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok30 (by rfl) (by rfl))⟩,
  ⟨15687, .support (SupportBatch56.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok30 (by rfl) (by rfl))⟩,
  ⟨15688, .support (SupportBatch56.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok30 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block270.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block270.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes270
