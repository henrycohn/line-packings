module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block188
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch53

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes188
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨30035, .support (SupportBatch53.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok13 (by rfl) (by rfl))⟩,
  ⟨30036, .support (SupportBatch53.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok13 (by rfl) (by rfl))⟩,
  ⟨30037, .support (SupportBatch53.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok13 (by rfl) (by rfl))⟩,
  ⟨30043, .support (SupportBatch53.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok14 (by rfl) (by rfl))⟩,
  ⟨30044, .support (SupportBatch53.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok14 (by rfl) (by rfl))⟩,
  ⟨30047, .support (SupportBatch53.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok14 (by rfl) (by rfl))⟩,
  ⟨30048, .support (SupportBatch53.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok14 (by rfl) (by rfl))⟩,
  ⟨30055, .support (SupportBatch53.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok15 (by rfl) (by rfl))⟩,
  ⟨30057, .support (SupportBatch53.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok15 (by rfl) (by rfl))⟩,
  ⟨30058, .support (SupportBatch53.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok15 (by rfl) (by rfl))⟩,
  ⟨30083, .support (SupportBatch53.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok15 (by rfl) (by rfl))⟩,
  ⟨30096, .support (SupportBatch53.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok16 (by rfl) (by rfl))⟩,
  ⟨30136, .support (SupportBatch53.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok16 (by rfl) (by rfl))⟩,
  ⟨30139, .support (SupportBatch53.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok16 (by rfl) (by rfl))⟩,
  ⟨30140, .support (SupportBatch53.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok16 (by rfl) (by rfl))⟩,
  ⟨30141, .support (SupportBatch53.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok17 (by rfl) (by rfl))⟩,
  ⟨30142, .support (SupportBatch53.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok17 (by rfl) (by rfl))⟩,
  ⟨30144, .support (SupportBatch53.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok17 (by rfl) (by rfl))⟩,
  ⟨30149, .support (SupportBatch53.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok17 (by rfl) (by rfl))⟩,
  ⟨30171, .support (SupportBatch53.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok18 (by rfl) (by rfl))⟩,
  ⟨30172, .support (SupportBatch53.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok18 (by rfl) (by rfl))⟩,
  ⟨30178, .support (SupportBatch53.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok18 (by rfl) (by rfl))⟩,
  ⟨30180, .support (SupportBatch53.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok18 (by rfl) (by rfl))⟩,
  ⟨30181, .support (SupportBatch53.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok19 (by rfl) (by rfl))⟩,
  ⟨30184, .support (SupportBatch53.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok19 (by rfl) (by rfl))⟩,
  ⟨30188, .support (SupportBatch53.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok19 (by rfl) (by rfl))⟩,
  ⟨30194, .support (SupportBatch53.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok19 (by rfl) (by rfl))⟩,
  ⟨30213, .support (SupportBatch53.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok20 (by rfl) (by rfl))⟩,
  ⟨30218, .support (SupportBatch53.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok20 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block188.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block188.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes188
