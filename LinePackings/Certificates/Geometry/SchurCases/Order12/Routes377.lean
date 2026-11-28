module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block377
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch74

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes377
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨20933, .support (SupportBatch74.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok27 (by rfl) (by rfl))⟩,
  ⟨20934, .support (SupportBatch74.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok27 (by rfl) (by rfl))⟩,
  ⟨20935, .support (SupportBatch74.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok27 (by rfl) (by rfl))⟩,
  ⟨20938, .support (SupportBatch74.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok27 (by rfl) (by rfl))⟩,
  ⟨20939, .support (SupportBatch74.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok28 (by rfl) (by rfl))⟩,
  ⟨20942, .support (SupportBatch74.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok28 (by rfl) (by rfl))⟩,
  ⟨20944, .support (SupportBatch74.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok28 (by rfl) (by rfl))⟩,
  ⟨20945, .support (SupportBatch74.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok28 (by rfl) (by rfl))⟩,
  ⟨20947, .support (SupportBatch74.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok29 (by rfl) (by rfl))⟩,
  ⟨20948, .support (SupportBatch74.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok29 (by rfl) (by rfl))⟩,
  ⟨20949, .support (SupportBatch74.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok29 (by rfl) (by rfl))⟩,
  ⟨20950, .support (SupportBatch74.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok29 (by rfl) (by rfl))⟩,
  ⟨20951, .support (SupportBatch74.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok30 (by rfl) (by rfl))⟩,
  ⟨20952, .support (SupportBatch74.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok30 (by rfl) (by rfl))⟩,
  ⟨20960, .support (SupportBatch74.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok30 (by rfl) (by rfl))⟩,
  ⟨20964, .support (SupportBatch74.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok30 (by rfl) (by rfl))⟩,
  ⟨20968, .support (SupportBatch74.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok31 (by rfl) (by rfl))⟩,
  ⟨20969, .support (SupportBatch74.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok31 (by rfl) (by rfl))⟩,
  ⟨20970, .support (SupportBatch74.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok31 (by rfl) (by rfl))⟩,
  ⟨20973, .support (SupportBatch74.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok31 (by rfl) (by rfl))⟩,
  ⟨20974, .support (SupportBatch74.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok32 (by rfl) (by rfl))⟩,
  ⟨20975, .support (SupportBatch74.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok32 (by rfl) (by rfl))⟩,
  ⟨20976, .support (SupportBatch74.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok32 (by rfl) (by rfl))⟩,
  ⟨20978, .support (SupportBatch74.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok32 (by rfl) (by rfl))⟩,
  ⟨20980, .support (SupportBatch74.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok33 (by rfl) (by rfl))⟩,
  ⟨20994, .support (SupportBatch74.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok34 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block377.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block377.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes377
