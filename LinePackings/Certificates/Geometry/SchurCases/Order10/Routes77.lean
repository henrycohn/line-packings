module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block77
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch8

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes77
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨7329, .support (SupportBatch8.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok28 (by rfl) (by rfl))⟩,
  ⟨7331, .support (SupportBatch8.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok28 (by rfl) (by rfl))⟩,
  ⟨7332, .support (SupportBatch8.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok29 (by rfl) (by rfl))⟩,
  ⟨7354, .support (SupportBatch8.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok29 (by rfl) (by rfl))⟩,
  ⟨7370, .support (SupportBatch8.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok30 (by rfl) (by rfl))⟩,
  ⟨7384, .support (SupportBatch8.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok30 (by rfl) (by rfl))⟩,
  ⟨7388, .support (SupportBatch8.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok30 (by rfl) (by rfl))⟩,
  ⟨7401, .support (SupportBatch8.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok31 (by rfl) (by rfl))⟩,
  ⟨7402, .support (SupportBatch8.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok31 (by rfl) (by rfl))⟩,
  ⟨7429, .support (SupportBatch8.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok31 (by rfl) (by rfl))⟩,
  ⟨7433, .support (SupportBatch8.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok31 (by rfl) (by rfl))⟩,
  ⟨7455, .support (SupportBatch8.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok32 (by rfl) (by rfl))⟩,
  ⟨7456, .support (SupportBatch8.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok32 (by rfl) (by rfl))⟩,
  ⟨7468, .support (SupportBatch8.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok33 (by rfl) (by rfl))⟩,
  ⟨7469, .support (SupportBatch8.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok33 (by rfl) (by rfl))⟩,
  ⟨7470, .support (SupportBatch8.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok33 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block77.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block77.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes77
