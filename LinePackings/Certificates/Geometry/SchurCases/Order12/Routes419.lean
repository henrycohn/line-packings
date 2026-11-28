module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block419
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch82

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes419
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨23687, .support (SupportBatch82.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok15 (by rfl) (by rfl))⟩,
  ⟨23688, .support (SupportBatch82.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok16 (by rfl) (by rfl))⟩,
  ⟨23689, .support (SupportBatch82.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok16 (by rfl) (by rfl))⟩,
  ⟨23694, .support (SupportBatch82.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok16 (by rfl) (by rfl))⟩,
  ⟨23695, .support (SupportBatch82.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok16 (by rfl) (by rfl))⟩,
  ⟨23696, .support (SupportBatch82.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok17 (by rfl) (by rfl))⟩,
  ⟨23697, .support (SupportBatch82.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok17 (by rfl) (by rfl))⟩,
  ⟨23698, .support (SupportBatch82.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok17 (by rfl) (by rfl))⟩,
  ⟨23705, .support (SupportBatch82.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok17 (by rfl) (by rfl))⟩,
  ⟨23707, .support (SupportBatch82.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok18 (by rfl) (by rfl))⟩,
  ⟨23708, .support (SupportBatch82.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok18 (by rfl) (by rfl))⟩,
  ⟨23709, .support (SupportBatch82.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok18 (by rfl) (by rfl))⟩,
  ⟨23710, .support (SupportBatch82.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok18 (by rfl) (by rfl))⟩,
  ⟨23717, .support (SupportBatch82.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok19 (by rfl) (by rfl))⟩,
  ⟨23718, .support (SupportBatch82.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok20 (by rfl) (by rfl))⟩,
  ⟨23719, .support (SupportBatch82.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok20 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block419.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block419.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes419
