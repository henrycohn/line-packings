module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block290
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch60

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes290
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨17198, .support (SupportBatch60.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok18 (by rfl) (by rfl))⟩,
  ⟨17199, .support (SupportBatch60.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok18 (by rfl) (by rfl))⟩,
  ⟨17200, .support (SupportBatch60.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok18 (by rfl) (by rfl))⟩,
  ⟨17206, .support (SupportBatch60.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok19 (by rfl) (by rfl))⟩,
  ⟨17208, .support (SupportBatch60.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok19 (by rfl) (by rfl))⟩,
  ⟨17209, .support (SupportBatch60.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok19 (by rfl) (by rfl))⟩,
  ⟨17211, .support (SupportBatch60.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok19 (by rfl) (by rfl))⟩,
  ⟨17212, .support (SupportBatch60.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok20 (by rfl) (by rfl))⟩,
  ⟨17217, .support (SupportBatch60.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok20 (by rfl) (by rfl))⟩,
  ⟨17224, .support (SupportBatch60.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok20 (by rfl) (by rfl))⟩,
  ⟨17228, .support (SupportBatch60.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok20 (by rfl) (by rfl))⟩,
  ⟨17230, .support (SupportBatch60.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok21 (by rfl) (by rfl))⟩,
  ⟨17231, .support (SupportBatch60.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok21 (by rfl) (by rfl))⟩,
  ⟨17233, .support (SupportBatch60.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok21 (by rfl) (by rfl))⟩,
  ⟨17234, .support (SupportBatch60.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok22 (by rfl) (by rfl))⟩,
  ⟨17239, .support (SupportBatch60.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok22 (by rfl) (by rfl))⟩,
  ⟨17241, .support (SupportBatch60.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok22 (by rfl) (by rfl))⟩,
  ⟨17246, .support (SupportBatch60.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok22 (by rfl) (by rfl))⟩,
  ⟨17247, .support (SupportBatch60.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok23 (by rfl) (by rfl))⟩,
  ⟨17249, .support (SupportBatch60.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok23 (by rfl) (by rfl))⟩,
  ⟨17253, .support (SupportBatch60.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok23 (by rfl) (by rfl))⟩,
  ⟨17261, .support (SupportBatch60.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok23 (by rfl) (by rfl))⟩,
  ⟨17272, .support (SupportBatch60.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok24 (by rfl) (by rfl))⟩,
  ⟨17284, .support (SupportBatch60.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok24 (by rfl) (by rfl))⟩,
  ⟨17286, .support (SupportBatch60.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok24 (by rfl) (by rfl))⟩,
  ⟨17287, .support (SupportBatch60.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok25 (by rfl) (by rfl))⟩,
  ⟨17295, .support (SupportBatch60.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok25 (by rfl) (by rfl))⟩,
  ⟨17297, .support (SupportBatch60.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok25 (by rfl) (by rfl))⟩,
  ⟨17301, .support (SupportBatch60.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok25 (by rfl) (by rfl))⟩,
  ⟨17304, .support (SupportBatch60.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok26 (by rfl) (by rfl))⟩,
  ⟨17305, .support (SupportBatch60.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok26 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block290.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block290.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes290
