module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block185
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch40

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes185
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11043, .support (SupportBatch40.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok12 (by rfl) (by rfl))⟩,
  ⟨11044, .support (SupportBatch40.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok12 (by rfl) (by rfl))⟩,
  ⟨11045, .support (SupportBatch40.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok12 (by rfl) (by rfl))⟩,
  ⟨11046, .support (SupportBatch40.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok12 (by rfl) (by rfl))⟩,
  ⟨11047, .support (SupportBatch40.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok13 (by rfl) (by rfl))⟩,
  ⟨11049, .support (SupportBatch40.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok13 (by rfl) (by rfl))⟩,
  ⟨11050, .support (SupportBatch40.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok13 (by rfl) (by rfl))⟩,
  ⟨11052, .support (SupportBatch40.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok13 (by rfl) (by rfl))⟩,
  ⟨11053, .support (SupportBatch40.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok14 (by rfl) (by rfl))⟩,
  ⟨11054, .support (SupportBatch40.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok14 (by rfl) (by rfl))⟩,
  ⟨11056, .support (SupportBatch40.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok14 (by rfl) (by rfl))⟩,
  ⟨11057, .support (SupportBatch40.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok14 (by rfl) (by rfl))⟩,
  ⟨11058, .support (SupportBatch40.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok15 (by rfl) (by rfl))⟩,
  ⟨11059, .support (SupportBatch40.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok15 (by rfl) (by rfl))⟩,
  ⟨11060, .support (SupportBatch40.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok15 (by rfl) (by rfl))⟩,
  ⟨11061, .support (SupportBatch40.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok15 (by rfl) (by rfl))⟩,
  ⟨11062, .support (SupportBatch40.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok16 (by rfl) (by rfl))⟩,
  ⟨11063, .support (SupportBatch40.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok16 (by rfl) (by rfl))⟩,
  ⟨11064, .support (SupportBatch40.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok16 (by rfl) (by rfl))⟩,
  ⟨11065, .support (SupportBatch40.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok16 (by rfl) (by rfl))⟩,
  ⟨11066, .support (SupportBatch40.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok17 (by rfl) (by rfl))⟩,
  ⟨11067, .support (SupportBatch40.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok17 (by rfl) (by rfl))⟩,
  ⟨11069, .support (SupportBatch40.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok17 (by rfl) (by rfl))⟩,
  ⟨11074, .support (SupportBatch40.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok18 (by rfl) (by rfl))⟩,
  ⟨11075, .support (SupportBatch40.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok18 (by rfl) (by rfl))⟩,
  ⟨11076, .support (SupportBatch40.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok19 (by rfl) (by rfl))⟩,
  ⟨11077, .support (SupportBatch40.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok19 (by rfl) (by rfl))⟩,
  ⟨11079, .support (SupportBatch40.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok19 (by rfl) (by rfl))⟩,
  ⟨11080, .support (SupportBatch40.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok19 (by rfl) (by rfl))⟩,
  ⟨11081, .support (SupportBatch40.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok20 (by rfl) (by rfl))⟩,
  ⟨11082, .support (SupportBatch40.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok20 (by rfl) (by rfl))⟩,
  ⟨11084, .support (SupportBatch40.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok20 (by rfl) (by rfl))⟩,
  ⟨11085, .support (SupportBatch40.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok20 (by rfl) (by rfl))⟩,
  ⟨11086, .support (SupportBatch40.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok21 (by rfl) (by rfl))⟩,
  ⟨11087, .support (SupportBatch40.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok21 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block185.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block185.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes185
