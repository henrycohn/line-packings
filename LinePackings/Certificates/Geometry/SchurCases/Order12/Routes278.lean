module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block278
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch58

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes278
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨16084, .support (SupportBatch58.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok15 (by rfl) (by rfl))⟩,
  ⟨16088, .support (SupportBatch58.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok16 (by rfl) (by rfl))⟩,
  ⟨16091, .support (SupportBatch58.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok16 (by rfl) (by rfl))⟩,
  ⟨16092, .support (SupportBatch58.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok16 (by rfl) (by rfl))⟩,
  ⟨16099, .support (SupportBatch58.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok16 (by rfl) (by rfl))⟩,
  ⟨16106, .support (SupportBatch58.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok17 (by rfl) (by rfl))⟩,
  ⟨16108, .support (SupportBatch58.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok17 (by rfl) (by rfl))⟩,
  ⟨16109, .support (SupportBatch58.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok17 (by rfl) (by rfl))⟩,
  ⟨16111, .support (SupportBatch58.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok17 (by rfl) (by rfl))⟩,
  ⟨16112, .support (SupportBatch58.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok18 (by rfl) (by rfl))⟩,
  ⟨16114, .support (SupportBatch58.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok18 (by rfl) (by rfl))⟩,
  ⟨16116, .support (SupportBatch58.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok18 (by rfl) (by rfl))⟩,
  ⟨16120, .support (SupportBatch58.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok18 (by rfl) (by rfl))⟩,
  ⟨16125, .support (SupportBatch58.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok19 (by rfl) (by rfl))⟩,
  ⟨16129, .support (SupportBatch58.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok19 (by rfl) (by rfl))⟩,
  ⟨16130, .support (SupportBatch58.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok19 (by rfl) (by rfl))⟩,
  ⟨16133, .support (SupportBatch58.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok19 (by rfl) (by rfl))⟩,
  ⟨16141, .support (SupportBatch58.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok20 (by rfl) (by rfl))⟩,
  ⟨16143, .support (SupportBatch58.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok20 (by rfl) (by rfl))⟩,
  ⟨16145, .support (SupportBatch58.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok20 (by rfl) (by rfl))⟩,
  ⟨16149, .support (SupportBatch58.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok20 (by rfl) (by rfl))⟩,
  ⟨16153, .support (SupportBatch58.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok21 (by rfl) (by rfl))⟩,
  ⟨16162, .support (SupportBatch58.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok21 (by rfl) (by rfl))⟩,
  ⟨16164, .support (SupportBatch58.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok21 (by rfl) (by rfl))⟩,
  ⟨16168, .support (SupportBatch58.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok21 (by rfl) (by rfl))⟩,
  ⟨16175, .support (SupportBatch58.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok22 (by rfl) (by rfl))⟩,
  ⟨16176, .support (SupportBatch58.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok22 (by rfl) (by rfl))⟩,
  ⟨16179, .support (SupportBatch58.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok22 (by rfl) (by rfl))⟩,
  ⟨16182, .support (SupportBatch58.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok22 (by rfl) (by rfl))⟩,
  ⟨16183, .support (SupportBatch58.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok23 (by rfl) (by rfl))⟩,
  ⟨16185, .support (SupportBatch58.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok23 (by rfl) (by rfl))⟩,
  ⟨16189, .support (SupportBatch58.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok23 (by rfl) (by rfl))⟩,
  ⟨16190, .support (SupportBatch58.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok23 (by rfl) (by rfl))⟩,
  ⟨16191, .support (SupportBatch58.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok24 (by rfl) (by rfl))⟩,
  ⟨16193, .support (SupportBatch58.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok24 (by rfl) (by rfl))⟩,
  ⟨16194, .support (SupportBatch58.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok24 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block278.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block278.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes278
