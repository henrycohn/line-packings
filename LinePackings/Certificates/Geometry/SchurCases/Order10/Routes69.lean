module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block69
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch7

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes69
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨6650, .support (SupportBatch7.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok38 (by rfl) (by rfl))⟩,
  ⟨6652, .support (SupportBatch7.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok39 (by rfl) (by rfl))⟩,
  ⟨6678, .support (SupportBatch7.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok39 (by rfl) (by rfl))⟩,
  ⟨6683, .support (SupportBatch7.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok39 (by rfl) (by rfl))⟩,
  ⟨6697, .support (SupportBatch7.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok40 (by rfl) (by rfl))⟩,
  ⟨6698, .support (SupportBatch7.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok40 (by rfl) (by rfl))⟩,
  ⟨6699, .support (SupportBatch7.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok40 (by rfl) (by rfl))⟩,
  ⟨6700, .support (SupportBatch7.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok40 (by rfl) (by rfl))⟩,
  ⟨6729, .support (SupportBatch7.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok41 (by rfl) (by rfl))⟩,
  ⟨6730, .support (SupportBatch7.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok41 (by rfl) (by rfl))⟩,
  ⟨6731, .support (SupportBatch7.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok41 (by rfl) (by rfl))⟩,
  ⟨6732, .support (SupportBatch7.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok41 (by rfl) (by rfl))⟩,
  ⟨6734, .support (SupportBatch7.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok42 (by rfl) (by rfl))⟩,
  ⟨6735, .support (SupportBatch7.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok42 (by rfl) (by rfl))⟩,
  ⟨6737, .support (SupportBatch7.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok42 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block69.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block69.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes69
