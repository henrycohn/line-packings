module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block307
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch63

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes307
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18127, .support (SupportBatch63.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok18 (by rfl) (by rfl))⟩,
  ⟨18128, .support (SupportBatch63.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok18 (by rfl) (by rfl))⟩,
  ⟨18129, .support (SupportBatch63.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok18 (by rfl) (by rfl))⟩,
  ⟨18130, .support (SupportBatch63.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok19 (by rfl) (by rfl))⟩,
  ⟨18132, .support (SupportBatch63.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok19 (by rfl) (by rfl))⟩,
  ⟨18133, .support (SupportBatch63.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok19 (by rfl) (by rfl))⟩,
  ⟨18134, .support (SupportBatch63.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok19 (by rfl) (by rfl))⟩,
  ⟨18135, .support (SupportBatch63.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok20 (by rfl) (by rfl))⟩,
  ⟨18136, .support (SupportBatch63.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok20 (by rfl) (by rfl))⟩,
  ⟨18137, .support (SupportBatch63.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok20 (by rfl) (by rfl))⟩,
  ⟨18138, .support (SupportBatch63.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok20 (by rfl) (by rfl))⟩,
  ⟨18139, .support (SupportBatch63.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok21 (by rfl) (by rfl))⟩,
  ⟨18140, .support (SupportBatch63.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok21 (by rfl) (by rfl))⟩,
  ⟨18142, .support (SupportBatch63.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok21 (by rfl) (by rfl))⟩,
  ⟨18143, .support (SupportBatch63.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok21 (by rfl) (by rfl))⟩,
  ⟨18144, .support (SupportBatch63.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok22 (by rfl) (by rfl))⟩,
  ⟨18145, .support (SupportBatch63.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok22 (by rfl) (by rfl))⟩,
  ⟨18146, .support (SupportBatch63.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok22 (by rfl) (by rfl))⟩,
  ⟨18147, .support (SupportBatch63.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok22 (by rfl) (by rfl))⟩,
  ⟨18148, .support (SupportBatch63.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok23 (by rfl) (by rfl))⟩,
  ⟨18149, .support (SupportBatch63.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok23 (by rfl) (by rfl))⟩,
  ⟨18151, .support (SupportBatch63.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok23 (by rfl) (by rfl))⟩,
  ⟨18154, .support (SupportBatch63.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok24 (by rfl) (by rfl))⟩,
  ⟨18157, .support (SupportBatch63.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok24 (by rfl) (by rfl))⟩,
  ⟨18158, .support (SupportBatch63.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok24 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block307.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block307.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes307
