module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block138
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch42

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes138
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨19009, .support (SupportBatch42.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok18 (by rfl) (by rfl))⟩,
  ⟨19010, .support (SupportBatch42.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok18 (by rfl) (by rfl))⟩,
  ⟨19013, .support (SupportBatch42.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok18 (by rfl) (by rfl))⟩,
  ⟨19015, .support (SupportBatch42.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok19 (by rfl) (by rfl))⟩,
  ⟨19018, .support (SupportBatch42.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok19 (by rfl) (by rfl))⟩,
  ⟨19024, .support (SupportBatch42.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok19 (by rfl) (by rfl))⟩,
  ⟨19028, .support (SupportBatch42.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok20 (by rfl) (by rfl))⟩,
  ⟨19029, .support (SupportBatch42.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok20 (by rfl) (by rfl))⟩,
  ⟨19033, .support (SupportBatch42.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok20 (by rfl) (by rfl))⟩,
  ⟨19035, .support (SupportBatch42.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok20 (by rfl) (by rfl))⟩,
  ⟨19036, .support (SupportBatch42.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok21 (by rfl) (by rfl))⟩,
  ⟨19038, .support (SupportBatch42.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok21 (by rfl) (by rfl))⟩,
  ⟨19039, .support (SupportBatch42.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok21 (by rfl) (by rfl))⟩,
  ⟨19041, .support (SupportBatch42.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok21 (by rfl) (by rfl))⟩,
  ⟨19045, .support (SupportBatch42.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok22 (by rfl) (by rfl))⟩,
  ⟨19046, .support (SupportBatch42.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok22 (by rfl) (by rfl))⟩,
  ⟨19048, .support (SupportBatch42.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok23 (by rfl) (by rfl))⟩,
  ⟨19050, .support (SupportBatch42.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok23 (by rfl) (by rfl))⟩,
  ⟨19053, .support (SupportBatch42.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok23 (by rfl) (by rfl))⟩,
  ⟨19054, .support (SupportBatch42.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok24 (by rfl) (by rfl))⟩,
  ⟨19057, .support (SupportBatch42.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok24 (by rfl) (by rfl))⟩,
  ⟨19060, .support (SupportBatch42.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok24 (by rfl) (by rfl))⟩,
  ⟨19061, .support (SupportBatch42.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok24 (by rfl) (by rfl))⟩,
  ⟨19063, .support (SupportBatch42.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok25 (by rfl) (by rfl))⟩,
  ⟨19064, .support (SupportBatch42.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok25 (by rfl) (by rfl))⟩,
  ⟨19069, .support (SupportBatch42.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok25 (by rfl) (by rfl))⟩,
  ⟨19070, .support (SupportBatch42.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok25 (by rfl) (by rfl))⟩,
  ⟨19078, .support (SupportBatch42.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok26 (by rfl) (by rfl))⟩,
  ⟨19079, .support (SupportBatch42.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok26 (by rfl) (by rfl))⟩,
  ⟨19082, .support (SupportBatch42.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok26 (by rfl) (by rfl))⟩,
  ⟨19084, .support (SupportBatch42.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok26 (by rfl) (by rfl))⟩,
  ⟨19086, .support (SupportBatch42.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok27 (by rfl) (by rfl))⟩,
  ⟨19087, .support (SupportBatch42.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok27 (by rfl) (by rfl))⟩,
  ⟨19089, .support (SupportBatch42.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok27 (by rfl) (by rfl))⟩,
  ⟨19092, .support (SupportBatch42.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok28 (by rfl) (by rfl))⟩,
  ⟨19093, .support (SupportBatch42.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok28 (by rfl) (by rfl))⟩,
  ⟨19095, .support (SupportBatch42.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok28 (by rfl) (by rfl))⟩,
  ⟨19096, .support (SupportBatch42.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok28 (by rfl) (by rfl))⟩,
  ⟨19102, .support (SupportBatch42.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok29 (by rfl) (by rfl))⟩,
  ⟨19113, .support (SupportBatch42.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok29 (by rfl) (by rfl))⟩,
  ⟨19115, .support (SupportBatch42.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok29 (by rfl) (by rfl))⟩,
  ⟨19116, .support (SupportBatch42.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok29 (by rfl) (by rfl))⟩,
  ⟨19121, .support (SupportBatch42.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok30 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block138.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block138.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes138
