module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block138
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch32

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes138
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9048, .support (SupportBatch32.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok15 (by rfl) (by rfl))⟩,
  ⟨9049, .support (SupportBatch32.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok16 (by rfl) (by rfl))⟩,
  ⟨9050, .support (SupportBatch32.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok16 (by rfl) (by rfl))⟩,
  ⟨9051, .support (SupportBatch32.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok16 (by rfl) (by rfl))⟩,
  ⟨9052, .support (SupportBatch32.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok16 (by rfl) (by rfl))⟩,
  ⟨9053, .support (SupportBatch32.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok17 (by rfl) (by rfl))⟩,
  ⟨9054, .support (SupportBatch32.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok17 (by rfl) (by rfl))⟩,
  ⟨9055, .support (SupportBatch32.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok17 (by rfl) (by rfl))⟩,
  ⟨9056, .support (SupportBatch32.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok17 (by rfl) (by rfl))⟩,
  ⟨9058, .support (SupportBatch32.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok18 (by rfl) (by rfl))⟩,
  ⟨9062, .support (SupportBatch32.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok18 (by rfl) (by rfl))⟩,
  ⟨9063, .support (SupportBatch32.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok18 (by rfl) (by rfl))⟩,
  ⟨9065, .support (SupportBatch32.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok18 (by rfl) (by rfl))⟩,
  ⟨9067, .support (SupportBatch32.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok19 (by rfl) (by rfl))⟩,
  ⟨9068, .support (SupportBatch32.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok19 (by rfl) (by rfl))⟩,
  ⟨9070, .support (SupportBatch32.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok19 (by rfl) (by rfl))⟩,
  ⟨9071, .support (SupportBatch32.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok19 (by rfl) (by rfl))⟩,
  ⟨9072, .support (SupportBatch32.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok20 (by rfl) (by rfl))⟩,
  ⟨9075, .support (SupportBatch32.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok20 (by rfl) (by rfl))⟩,
  ⟨9076, .support (SupportBatch32.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok20 (by rfl) (by rfl))⟩,
  ⟨9077, .support (SupportBatch32.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok20 (by rfl) (by rfl))⟩,
  ⟨9079, .support (SupportBatch32.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok21 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block138.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block138.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes138
