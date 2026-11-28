module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block227
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch48

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes227
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12979, .support (SupportBatch48.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok16 (by rfl) (by rfl))⟩,
  ⟨12981, .support (SupportBatch48.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok16 (by rfl) (by rfl))⟩,
  ⟨12982, .support (SupportBatch48.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok17 (by rfl) (by rfl))⟩,
  ⟨12983, .support (SupportBatch48.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok17 (by rfl) (by rfl))⟩,
  ⟨12984, .support (SupportBatch48.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok17 (by rfl) (by rfl))⟩,
  ⟨12985, .support (SupportBatch48.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok17 (by rfl) (by rfl))⟩,
  ⟨12986, .support (SupportBatch48.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok18 (by rfl) (by rfl))⟩,
  ⟨12987, .support (SupportBatch48.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok18 (by rfl) (by rfl))⟩,
  ⟨12988, .support (SupportBatch48.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok18 (by rfl) (by rfl))⟩,
  ⟨12989, .support (SupportBatch48.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok18 (by rfl) (by rfl))⟩,
  ⟨12990, .support (SupportBatch48.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok19 (by rfl) (by rfl))⟩,
  ⟨12991, .support (SupportBatch48.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok19 (by rfl) (by rfl))⟩,
  ⟨12992, .support (SupportBatch48.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok19 (by rfl) (by rfl))⟩,
  ⟨12993, .support (SupportBatch48.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok19 (by rfl) (by rfl))⟩,
  ⟨12994, .support (SupportBatch48.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok20 (by rfl) (by rfl))⟩,
  ⟨12995, .support (SupportBatch48.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok20 (by rfl) (by rfl))⟩,
  ⟨12996, .support (SupportBatch48.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok20 (by rfl) (by rfl))⟩,
  ⟨12997, .support (SupportBatch48.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok20 (by rfl) (by rfl))⟩,
  ⟨12999, .support (SupportBatch48.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok21 (by rfl) (by rfl))⟩,
  ⟨13000, .support (SupportBatch48.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok21 (by rfl) (by rfl))⟩,
  ⟨13001, .support (SupportBatch48.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok21 (by rfl) (by rfl))⟩,
  ⟨13002, .support (SupportBatch48.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok21 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block227.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block227.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes227
