module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block165
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch48

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes165
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨24040, .support (SupportBatch48.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok14 (by rfl) (by rfl))⟩,
  ⟨24041, .support (SupportBatch48.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok15 (by rfl) (by rfl))⟩,
  ⟨24042, .support (SupportBatch48.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok15 (by rfl) (by rfl))⟩,
  ⟨24044, .support (SupportBatch48.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok15 (by rfl) (by rfl))⟩,
  ⟨24046, .support (SupportBatch48.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok15 (by rfl) (by rfl))⟩,
  ⟨24047, .support (SupportBatch48.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok16 (by rfl) (by rfl))⟩,
  ⟨24048, .support (SupportBatch48.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok16 (by rfl) (by rfl))⟩,
  ⟨24050, .support (SupportBatch48.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok16 (by rfl) (by rfl))⟩,
  ⟨24054, .support (SupportBatch48.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok17 (by rfl) (by rfl))⟩,
  ⟨24055, .support (SupportBatch48.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok17 (by rfl) (by rfl))⟩,
  ⟨24057, .support (SupportBatch48.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok17 (by rfl) (by rfl))⟩,
  ⟨24059, .support (SupportBatch48.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok18 (by rfl) (by rfl))⟩,
  ⟨24060, .support (SupportBatch48.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok18 (by rfl) (by rfl))⟩,
  ⟨24062, .support (SupportBatch48.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok18 (by rfl) (by rfl))⟩,
  ⟨24068, .support (SupportBatch48.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok18 (by rfl) (by rfl))⟩,
  ⟨24085, .support (SupportBatch48.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok19 (by rfl) (by rfl))⟩,
  ⟨24095, .support (SupportBatch48.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok19 (by rfl) (by rfl))⟩,
  ⟨24098, .support (SupportBatch48.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok19 (by rfl) (by rfl))⟩,
  ⟨24104, .support (SupportBatch48.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok19 (by rfl) (by rfl))⟩,
  ⟨24107, .support (SupportBatch48.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok20 (by rfl) (by rfl))⟩,
  ⟨24110, .support (SupportBatch48.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok20 (by rfl) (by rfl))⟩,
  ⟨24111, .support (SupportBatch48.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok20 (by rfl) (by rfl))⟩,
  ⟨24112, .support (SupportBatch48.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok20 (by rfl) (by rfl))⟩,
  ⟨24113, .support (SupportBatch48.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok21 (by rfl) (by rfl))⟩,
  ⟨24114, .support (SupportBatch48.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok21 (by rfl) (by rfl))⟩,
  ⟨24115, .support (SupportBatch48.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok21 (by rfl) (by rfl))⟩,
  ⟨24116, .support (SupportBatch48.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok21 (by rfl) (by rfl))⟩,
  ⟨24117, .support (SupportBatch48.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok22 (by rfl) (by rfl))⟩,
  ⟨24120, .support (SupportBatch48.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok22 (by rfl) (by rfl))⟩,
  ⟨24121, .support (SupportBatch48.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok22 (by rfl) (by rfl))⟩,
  ⟨24126, .support (SupportBatch48.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok22 (by rfl) (by rfl))⟩,
  ⟨24127, .support (SupportBatch48.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok23 (by rfl) (by rfl))⟩,
  ⟨24128, .support (SupportBatch48.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok23 (by rfl) (by rfl))⟩,
  ⟨24130, .support (SupportBatch48.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok23 (by rfl) (by rfl))⟩,
  ⟨24131, .support (SupportBatch48.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok24 (by rfl) (by rfl))⟩,
  ⟨24132, .support (SupportBatch48.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok24 (by rfl) (by rfl))⟩,
  ⟨24133, .support (SupportBatch48.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok24 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block165.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block165.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes165
