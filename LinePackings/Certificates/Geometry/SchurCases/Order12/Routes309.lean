module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block309
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch63
public import LinePackings.Certificates.Cases.Order12.SupportBatch64

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes309
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18183, .support (SupportBatch63.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok29 (by rfl) (by rfl))⟩,
  ⟨18184, .support (SupportBatch63.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok29 (by rfl) (by rfl))⟩,
  ⟨18185, .support (SupportBatch63.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok30 (by rfl) (by rfl))⟩,
  ⟨18186, .support (SupportBatch63.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok30 (by rfl) (by rfl))⟩,
  ⟨18188, .support (SupportBatch63.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok30 (by rfl) (by rfl))⟩,
  ⟨18189, .support (SupportBatch63.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok30 (by rfl) (by rfl))⟩,
  ⟨18191, .support (SupportBatch63.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok31 (by rfl) (by rfl))⟩,
  ⟨18192, .support (SupportBatch63.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok31 (by rfl) (by rfl))⟩,
  ⟨18194, .support (SupportBatch63.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok31 (by rfl) (by rfl))⟩,
  ⟨18195, .support (SupportBatch63.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok31 (by rfl) (by rfl))⟩,
  ⟨18196, .support (SupportBatch63.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok32 (by rfl) (by rfl))⟩,
  ⟨18197, .support (SupportBatch63.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok32 (by rfl) (by rfl))⟩,
  ⟨18200, .support (SupportBatch63.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok32 (by rfl) (by rfl))⟩,
  ⟨18204, .support (SupportBatch63.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok33 (by rfl) (by rfl))⟩,
  ⟨18208, .support (SupportBatch64.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok0 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block309.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block309.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes309
