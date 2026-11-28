module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block322
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch65

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes322
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18527, .support (SupportBatch65.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok19 (by rfl) (by rfl))⟩,
  ⟨18528, .support (SupportBatch65.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok20 (by rfl) (by rfl))⟩,
  ⟨18529, .support (SupportBatch65.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok20 (by rfl) (by rfl))⟩,
  ⟨18530, .support (SupportBatch65.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok20 (by rfl) (by rfl))⟩,
  ⟨18531, .support (SupportBatch65.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok20 (by rfl) (by rfl))⟩,
  ⟨18532, .support (SupportBatch65.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok21 (by rfl) (by rfl))⟩,
  ⟨18533, .support (SupportBatch65.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok21 (by rfl) (by rfl))⟩,
  ⟨18535, .support (SupportBatch65.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok21 (by rfl) (by rfl))⟩,
  ⟨18536, .support (SupportBatch65.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok21 (by rfl) (by rfl))⟩,
  ⟨18537, .support (SupportBatch65.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok22 (by rfl) (by rfl))⟩,
  ⟨18538, .support (SupportBatch65.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok22 (by rfl) (by rfl))⟩,
  ⟨18540, .support (SupportBatch65.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok22 (by rfl) (by rfl))⟩,
  ⟨18541, .support (SupportBatch65.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok22 (by rfl) (by rfl))⟩,
  ⟨18542, .support (SupportBatch65.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok23 (by rfl) (by rfl))⟩,
  ⟨18544, .support (SupportBatch65.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok23 (by rfl) (by rfl))⟩,
  ⟨18546, .support (SupportBatch65.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block322.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block322.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes322
