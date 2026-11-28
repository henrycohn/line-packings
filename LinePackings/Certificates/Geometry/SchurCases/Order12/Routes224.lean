module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block224
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch47

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes224
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12843, .support (SupportBatch47.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok28 (by rfl) (by rfl))⟩,
  ⟨12844, .support (SupportBatch47.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok29 (by rfl) (by rfl))⟩,
  ⟨12845, .support (SupportBatch47.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok29 (by rfl) (by rfl))⟩,
  ⟨12846, .support (SupportBatch47.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok29 (by rfl) (by rfl))⟩,
  ⟨12847, .support (SupportBatch47.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok29 (by rfl) (by rfl))⟩,
  ⟨12848, .support (SupportBatch47.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok30 (by rfl) (by rfl))⟩,
  ⟨12850, .support (SupportBatch47.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok30 (by rfl) (by rfl))⟩,
  ⟨12851, .support (SupportBatch47.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok30 (by rfl) (by rfl))⟩,
  ⟨12852, .support (SupportBatch47.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok30 (by rfl) (by rfl))⟩,
  ⟨12853, .support (SupportBatch47.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok31 (by rfl) (by rfl))⟩,
  ⟨12854, .support (SupportBatch47.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok31 (by rfl) (by rfl))⟩,
  ⟨12855, .support (SupportBatch47.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok31 (by rfl) (by rfl))⟩,
  ⟨12856, .support (SupportBatch47.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok31 (by rfl) (by rfl))⟩,
  ⟨12857, .support (SupportBatch47.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok32 (by rfl) (by rfl))⟩,
  ⟨12858, .support (SupportBatch47.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok32 (by rfl) (by rfl))⟩,
  ⟨12859, .support (SupportBatch47.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok32 (by rfl) (by rfl))⟩,
  ⟨12862, .support (SupportBatch47.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok32 (by rfl) (by rfl))⟩,
  ⟨12863, .support (SupportBatch47.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok33 (by rfl) (by rfl))⟩,
  ⟨12866, .support (SupportBatch47.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok33 (by rfl) (by rfl))⟩,
  ⟨12867, .support (SupportBatch47.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok34 (by rfl) (by rfl))⟩,
  ⟨12868, .support (SupportBatch47.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok34 (by rfl) (by rfl))⟩,
  ⟨12869, .support (SupportBatch47.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok34 (by rfl) (by rfl))⟩,
  ⟨12870, .support (SupportBatch47.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok34 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block224.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block224.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes224
