module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block170
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch49

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes170
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨24517, .support (SupportBatch49.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok19 (by rfl) (by rfl))⟩,
  ⟨24535, .support (SupportBatch49.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok19 (by rfl) (by rfl))⟩,
  ⟨24543, .support (SupportBatch49.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok19 (by rfl) (by rfl))⟩,
  ⟨24555, .support (SupportBatch49.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok19 (by rfl) (by rfl))⟩,
  ⟨24556, .support (SupportBatch49.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok20 (by rfl) (by rfl))⟩,
  ⟨24559, .support (SupportBatch49.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok20 (by rfl) (by rfl))⟩,
  ⟨24560, .support (SupportBatch49.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok20 (by rfl) (by rfl))⟩,
  ⟨24562, .support (SupportBatch49.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok21 (by rfl) (by rfl))⟩,
  ⟨24565, .support (SupportBatch49.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok21 (by rfl) (by rfl))⟩,
  ⟨24567, .support (SupportBatch49.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok21 (by rfl) (by rfl))⟩,
  ⟨24568, .support (SupportBatch49.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok21 (by rfl) (by rfl))⟩,
  ⟨24576, .support (SupportBatch49.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok22 (by rfl) (by rfl))⟩,
  ⟨24577, .support (SupportBatch49.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok22 (by rfl) (by rfl))⟩,
  ⟨24578, .support (SupportBatch49.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok22 (by rfl) (by rfl))⟩,
  ⟨24580, .support (SupportBatch49.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok22 (by rfl) (by rfl))⟩,
  ⟨24581, .support (SupportBatch49.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok23 (by rfl) (by rfl))⟩,
  ⟨24582, .support (SupportBatch49.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok23 (by rfl) (by rfl))⟩,
  ⟨24588, .support (SupportBatch49.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok23 (by rfl) (by rfl))⟩,
  ⟨24589, .support (SupportBatch49.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok23 (by rfl) (by rfl))⟩,
  ⟨24592, .support (SupportBatch49.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok24 (by rfl) (by rfl))⟩,
  ⟨24593, .support (SupportBatch49.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok24 (by rfl) (by rfl))⟩,
  ⟨24596, .support (SupportBatch49.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok24 (by rfl) (by rfl))⟩,
  ⟨24611, .support (SupportBatch49.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok25 (by rfl) (by rfl))⟩,
  ⟨24613, .support (SupportBatch49.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok25 (by rfl) (by rfl))⟩,
  ⟨24621, .support (SupportBatch49.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok25 (by rfl) (by rfl))⟩,
  ⟨24622, .support (SupportBatch49.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok25 (by rfl) (by rfl))⟩,
  ⟨24623, .support (SupportBatch49.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok26 (by rfl) (by rfl))⟩,
  ⟨24624, .support (SupportBatch49.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok26 (by rfl) (by rfl))⟩,
  ⟨24627, .support (SupportBatch49.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok26 (by rfl) (by rfl))⟩,
  ⟨24633, .support (SupportBatch49.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok26 (by rfl) (by rfl))⟩,
  ⟨24643, .support (SupportBatch49.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok27 (by rfl) (by rfl))⟩,
  ⟨24648, .support (SupportBatch49.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok27 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block170.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block170.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes170
