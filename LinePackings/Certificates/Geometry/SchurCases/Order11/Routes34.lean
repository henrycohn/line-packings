module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block34
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch12

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes34
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨6090, .support (SupportBatch12.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok18 (by rfl) (by rfl))⟩,
  ⟨6092, .support (SupportBatch12.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok18 (by rfl) (by rfl))⟩,
  ⟨6093, .support (SupportBatch12.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok19 (by rfl) (by rfl))⟩,
  ⟨6095, .support (SupportBatch12.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok19 (by rfl) (by rfl))⟩,
  ⟨6096, .support (SupportBatch12.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok19 (by rfl) (by rfl))⟩,
  ⟨6098, .support (SupportBatch12.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok19 (by rfl) (by rfl))⟩,
  ⟨6099, .support (SupportBatch12.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok20 (by rfl) (by rfl))⟩,
  ⟨6105, .support (SupportBatch12.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok20 (by rfl) (by rfl))⟩,
  ⟨6106, .support (SupportBatch12.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok20 (by rfl) (by rfl))⟩,
  ⟨6108, .support (SupportBatch12.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok20 (by rfl) (by rfl))⟩,
  ⟨6109, .support (SupportBatch12.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok21 (by rfl) (by rfl))⟩,
  ⟨6110, .support (SupportBatch12.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok21 (by rfl) (by rfl))⟩,
  ⟨6111, .support (SupportBatch12.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok21 (by rfl) (by rfl))⟩,
  ⟨6112, .support (SupportBatch12.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok21 (by rfl) (by rfl))⟩,
  ⟨6114, .support (SupportBatch12.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok22 (by rfl) (by rfl))⟩,
  ⟨6115, .support (SupportBatch12.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok22 (by rfl) (by rfl))⟩,
  ⟨6116, .support (SupportBatch12.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok22 (by rfl) (by rfl))⟩,
  ⟨6118, .support (SupportBatch12.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok22 (by rfl) (by rfl))⟩,
  ⟨6119, .support (SupportBatch12.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok23 (by rfl) (by rfl))⟩,
  ⟨6120, .support (SupportBatch12.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok23 (by rfl) (by rfl))⟩,
  ⟨6122, .support (SupportBatch12.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok23 (by rfl) (by rfl))⟩,
  ⟨6124, .support (SupportBatch12.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok23 (by rfl) (by rfl))⟩,
  ⟨6127, .support (SupportBatch12.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok24 (by rfl) (by rfl))⟩,
  ⟨6129, .support (SupportBatch12.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok24 (by rfl) (by rfl))⟩,
  ⟨6132, .support (SupportBatch12.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok24 (by rfl) (by rfl))⟩,
  ⟨6138, .support (SupportBatch12.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok24 (by rfl) (by rfl))⟩,
  ⟨6139, .support (SupportBatch12.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok25 (by rfl) (by rfl))⟩,
  ⟨6142, .support (SupportBatch12.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok25 (by rfl) (by rfl))⟩,
  ⟨6143, .support (SupportBatch12.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok25 (by rfl) (by rfl))⟩,
  ⟨6144, .support (SupportBatch12.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok26 (by rfl) (by rfl))⟩,
  ⟨6145, .support (SupportBatch12.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok26 (by rfl) (by rfl))⟩,
  ⟨6146, .support (SupportBatch12.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok26 (by rfl) (by rfl))⟩,
  ⟨6148, .support (SupportBatch12.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok26 (by rfl) (by rfl))⟩,
  ⟨6149, .support (SupportBatch12.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok27 (by rfl) (by rfl))⟩,
  ⟨6151, .support (SupportBatch12.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok27 (by rfl) (by rfl))⟩,
  ⟨6152, .support (SupportBatch12.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok27 (by rfl) (by rfl))⟩,
  ⟨6153, .support (SupportBatch12.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok27 (by rfl) (by rfl))⟩,
  ⟨6154, .support (SupportBatch12.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok28 (by rfl) (by rfl))⟩,
  ⟨6155, .support (SupportBatch12.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok28 (by rfl) (by rfl))⟩,
  ⟨6157, .support (SupportBatch12.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok28 (by rfl) (by rfl))⟩,
  ⟨6159, .support (SupportBatch12.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok28 (by rfl) (by rfl))⟩,
  ⟨6163, .support (SupportBatch12.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok29 (by rfl) (by rfl))⟩,
  ⟨6164, .support (SupportBatch12.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok29 (by rfl) (by rfl))⟩,
  ⟨6166, .support (SupportBatch12.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok29 (by rfl) (by rfl))⟩,
  ⟨6167, .support (SupportBatch12.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block34.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block34.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes34
