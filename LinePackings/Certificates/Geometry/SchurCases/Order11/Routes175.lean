module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block175
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch50

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes175
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨25199, .support (SupportBatch50.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok16 (by rfl) (by rfl))⟩,
  ⟨25200, .support (SupportBatch50.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok16 (by rfl) (by rfl))⟩,
  ⟨25205, .support (SupportBatch50.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok16 (by rfl) (by rfl))⟩,
  ⟨25210, .support (SupportBatch50.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok16 (by rfl) (by rfl))⟩,
  ⟨25211, .support (SupportBatch50.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok17 (by rfl) (by rfl))⟩,
  ⟨25214, .support (SupportBatch50.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok17 (by rfl) (by rfl))⟩,
  ⟨25219, .support (SupportBatch50.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok17 (by rfl) (by rfl))⟩,
  ⟨25223, .support (SupportBatch50.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok17 (by rfl) (by rfl))⟩,
  ⟨25224, .support (SupportBatch50.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok18 (by rfl) (by rfl))⟩,
  ⟨25226, .support (SupportBatch50.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok18 (by rfl) (by rfl))⟩,
  ⟨25227, .support (SupportBatch50.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok18 (by rfl) (by rfl))⟩,
  ⟨25229, .support (SupportBatch50.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok19 (by rfl) (by rfl))⟩,
  ⟨25230, .support (SupportBatch50.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok19 (by rfl) (by rfl))⟩,
  ⟨25231, .support (SupportBatch50.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok19 (by rfl) (by rfl))⟩,
  ⟨25238, .support (SupportBatch50.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok19 (by rfl) (by rfl))⟩,
  ⟨25243, .support (SupportBatch50.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok20 (by rfl) (by rfl))⟩,
  ⟨25244, .support (SupportBatch50.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok20 (by rfl) (by rfl))⟩,
  ⟨25249, .support (SupportBatch50.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok20 (by rfl) (by rfl))⟩,
  ⟨25251, .support (SupportBatch50.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok20 (by rfl) (by rfl))⟩,
  ⟨25256, .support (SupportBatch50.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok21 (by rfl) (by rfl))⟩,
  ⟨25257, .support (SupportBatch50.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok21 (by rfl) (by rfl))⟩,
  ⟨25259, .support (SupportBatch50.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok21 (by rfl) (by rfl))⟩,
  ⟨25266, .support (SupportBatch50.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok21 (by rfl) (by rfl))⟩,
  ⟨25269, .support (SupportBatch50.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok22 (by rfl) (by rfl))⟩,
  ⟨25271, .support (SupportBatch50.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok22 (by rfl) (by rfl))⟩,
  ⟨25283, .support (SupportBatch50.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok23 (by rfl) (by rfl))⟩,
  ⟨25287, .support (SupportBatch50.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok23 (by rfl) (by rfl))⟩,
  ⟨25288, .support (SupportBatch50.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok23 (by rfl) (by rfl))⟩,
  ⟨25289, .support (SupportBatch50.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok23 (by rfl) (by rfl))⟩,
  ⟨25290, .support (SupportBatch50.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok24 (by rfl) (by rfl))⟩,
  ⟨25291, .support (SupportBatch50.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok24 (by rfl) (by rfl))⟩,
  ⟨25292, .support (SupportBatch50.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok24 (by rfl) (by rfl))⟩,
  ⟨25293, .support (SupportBatch50.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok24 (by rfl) (by rfl))⟩,
  ⟨25295, .support (SupportBatch50.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok25 (by rfl) (by rfl))⟩,
  ⟨25296, .support (SupportBatch50.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok25 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block175.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block175.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes175
