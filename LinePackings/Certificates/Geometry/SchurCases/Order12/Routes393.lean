module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block393
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch77

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes393
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨22000, .support (SupportBatch77.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch77.ok15 (by rfl) (by rfl))⟩,
  ⟨22003, .support (SupportBatch77.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch77.ok16 (by rfl) (by rfl))⟩,
  ⟨22009, .support (SupportBatch77.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch77.ok17 (by rfl) (by rfl))⟩,
  ⟨22010, .support (SupportBatch77.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch77.ok17 (by rfl) (by rfl))⟩,
  ⟨22012, .support (SupportBatch77.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch77.ok17 (by rfl) (by rfl))⟩,
  ⟨22014, .support (SupportBatch77.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch77.ok18 (by rfl) (by rfl))⟩,
  ⟨22015, .support (SupportBatch77.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch77.ok18 (by rfl) (by rfl))⟩,
  ⟨22016, .support (SupportBatch77.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch77.ok18 (by rfl) (by rfl))⟩,
  ⟨22020, .support (SupportBatch77.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch77.ok19 (by rfl) (by rfl))⟩,
  ⟨22022, .support (SupportBatch77.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch77.ok19 (by rfl) (by rfl))⟩,
  ⟨22032, .support (SupportBatch77.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch77.ok19 (by rfl) (by rfl))⟩,
  ⟨22034, .support (SupportBatch77.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch77.ok20 (by rfl) (by rfl))⟩,
  ⟨22036, .support (SupportBatch77.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch77.ok20 (by rfl) (by rfl))⟩,
  ⟨22040, .support (SupportBatch77.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch77.ok20 (by rfl) (by rfl))⟩,
  ⟨22042, .support (SupportBatch77.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch77.ok20 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block393.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block393.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes393
