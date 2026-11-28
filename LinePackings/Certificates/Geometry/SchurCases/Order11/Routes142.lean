module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block142
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch43

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes142
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨19588, .support (SupportBatch43.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok18 (by rfl) (by rfl))⟩,
  ⟨19589, .support (SupportBatch43.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok19 (by rfl) (by rfl))⟩,
  ⟨19590, .support (SupportBatch43.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok19 (by rfl) (by rfl))⟩,
  ⟨19592, .support (SupportBatch43.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok19 (by rfl) (by rfl))⟩,
  ⟨19593, .support (SupportBatch43.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok19 (by rfl) (by rfl))⟩,
  ⟨19595, .support (SupportBatch43.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok20 (by rfl) (by rfl))⟩,
  ⟨19596, .support (SupportBatch43.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok20 (by rfl) (by rfl))⟩,
  ⟨19597, .support (SupportBatch43.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok20 (by rfl) (by rfl))⟩,
  ⟨19601, .support (SupportBatch43.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok20 (by rfl) (by rfl))⟩,
  ⟨19604, .support (SupportBatch43.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok21 (by rfl) (by rfl))⟩,
  ⟨19612, .support (SupportBatch43.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok21 (by rfl) (by rfl))⟩,
  ⟨19616, .support (SupportBatch43.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok21 (by rfl) (by rfl))⟩,
  ⟨19621, .support (SupportBatch43.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok22 (by rfl) (by rfl))⟩,
  ⟨19626, .support (SupportBatch43.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok22 (by rfl) (by rfl))⟩,
  ⟨19632, .support (SupportBatch43.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok23 (by rfl) (by rfl))⟩,
  ⟨19633, .support (SupportBatch43.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok23 (by rfl) (by rfl))⟩,
  ⟨19637, .support (SupportBatch43.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok23 (by rfl) (by rfl))⟩,
  ⟨19638, .support (SupportBatch43.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok23 (by rfl) (by rfl))⟩,
  ⟨19639, .support (SupportBatch43.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok24 (by rfl) (by rfl))⟩,
  ⟨19641, .support (SupportBatch43.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok24 (by rfl) (by rfl))⟩,
  ⟨19642, .support (SupportBatch43.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok24 (by rfl) (by rfl))⟩,
  ⟨19643, .support (SupportBatch43.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok24 (by rfl) (by rfl))⟩,
  ⟨19647, .support (SupportBatch43.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok25 (by rfl) (by rfl))⟩,
  ⟨19650, .support (SupportBatch43.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok25 (by rfl) (by rfl))⟩,
  ⟨19651, .support (SupportBatch43.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok25 (by rfl) (by rfl))⟩,
  ⟨19656, .support (SupportBatch43.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok25 (by rfl) (by rfl))⟩,
  ⟨19665, .support (SupportBatch43.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok26 (by rfl) (by rfl))⟩,
  ⟨19673, .support (SupportBatch43.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok26 (by rfl) (by rfl))⟩,
  ⟨19675, .support (SupportBatch43.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok27 (by rfl) (by rfl))⟩,
  ⟨19677, .support (SupportBatch43.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok27 (by rfl) (by rfl))⟩,
  ⟨19680, .support (SupportBatch43.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok27 (by rfl) (by rfl))⟩,
  ⟨19683, .support (SupportBatch43.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok27 (by rfl) (by rfl))⟩,
  ⟨19686, .support (SupportBatch43.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok28 (by rfl) (by rfl))⟩,
  ⟨19689, .support (SupportBatch43.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok28 (by rfl) (by rfl))⟩,
  ⟨19695, .support (SupportBatch43.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok28 (by rfl) (by rfl))⟩,
  ⟨19706, .support (SupportBatch43.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok28 (by rfl) (by rfl))⟩,
  ⟨19719, .support (SupportBatch43.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok29 (by rfl) (by rfl))⟩,
  ⟨19721, .support (SupportBatch43.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok29 (by rfl) (by rfl))⟩,
  ⟨19723, .support (SupportBatch43.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok29 (by rfl) (by rfl))⟩,
  ⟨19734, .support (SupportBatch43.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok29 (by rfl) (by rfl))⟩,
  ⟨19736, .support (SupportBatch43.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok30 (by rfl) (by rfl))⟩,
  ⟨19737, .support (SupportBatch43.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok30 (by rfl) (by rfl))⟩,
  ⟨19738, .support (SupportBatch43.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok30 (by rfl) (by rfl))⟩,
  ⟨19739, .support (SupportBatch43.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok30 (by rfl) (by rfl))⟩,
  ⟨19745, .support (SupportBatch43.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok31 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block142.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block142.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes142
