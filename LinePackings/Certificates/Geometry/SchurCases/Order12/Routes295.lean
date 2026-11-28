module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block295
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch61

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes295
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨17543, .support (SupportBatch61.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok16 (by rfl) (by rfl))⟩,
  ⟨17547, .support (SupportBatch61.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok17 (by rfl) (by rfl))⟩,
  ⟨17550, .support (SupportBatch61.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok17 (by rfl) (by rfl))⟩,
  ⟨17551, .support (SupportBatch61.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok17 (by rfl) (by rfl))⟩,
  ⟨17553, .support (SupportBatch61.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok18 (by rfl) (by rfl))⟩,
  ⟨17554, .support (SupportBatch61.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok18 (by rfl) (by rfl))⟩,
  ⟨17557, .support (SupportBatch61.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok18 (by rfl) (by rfl))⟩,
  ⟨17558, .support (SupportBatch61.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok18 (by rfl) (by rfl))⟩,
  ⟨17560, .support (SupportBatch61.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok19 (by rfl) (by rfl))⟩,
  ⟨17561, .support (SupportBatch61.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok19 (by rfl) (by rfl))⟩,
  ⟨17562, .support (SupportBatch61.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok19 (by rfl) (by rfl))⟩,
  ⟨17563, .support (SupportBatch61.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok19 (by rfl) (by rfl))⟩,
  ⟨17565, .support (SupportBatch61.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok20 (by rfl) (by rfl))⟩,
  ⟨17566, .support (SupportBatch61.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok20 (by rfl) (by rfl))⟩,
  ⟨17567, .support (SupportBatch61.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok20 (by rfl) (by rfl))⟩,
  ⟨17568, .support (SupportBatch61.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok20 (by rfl) (by rfl))⟩,
  ⟨17570, .support (SupportBatch61.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok21 (by rfl) (by rfl))⟩,
  ⟨17571, .support (SupportBatch61.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok21 (by rfl) (by rfl))⟩,
  ⟨17579, .support (SupportBatch61.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok21 (by rfl) (by rfl))⟩,
  ⟨17585, .support (SupportBatch61.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok21 (by rfl) (by rfl))⟩,
  ⟨17586, .support (SupportBatch61.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok22 (by rfl) (by rfl))⟩,
  ⟨17594, .support (SupportBatch61.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok22 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block295.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block295.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes295
