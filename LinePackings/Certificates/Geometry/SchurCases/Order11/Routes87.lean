module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block87
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch28

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes87
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨13682, .support (SupportBatch28.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok21 (by rfl) (by rfl))⟩,
  ⟨13683, .support (SupportBatch28.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok21 (by rfl) (by rfl))⟩,
  ⟨13684, .support (SupportBatch28.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok21 (by rfl) (by rfl))⟩,
  ⟨13685, .support (SupportBatch28.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok21 (by rfl) (by rfl))⟩,
  ⟨13686, .support (SupportBatch28.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok22 (by rfl) (by rfl))⟩,
  ⟨13687, .support (SupportBatch28.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok22 (by rfl) (by rfl))⟩,
  ⟨13688, .support (SupportBatch28.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok22 (by rfl) (by rfl))⟩,
  ⟨13689, .support (SupportBatch28.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok22 (by rfl) (by rfl))⟩,
  ⟨13690, .support (SupportBatch28.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok23 (by rfl) (by rfl))⟩,
  ⟨13692, .support (SupportBatch28.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok23 (by rfl) (by rfl))⟩,
  ⟨13693, .support (SupportBatch28.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok23 (by rfl) (by rfl))⟩,
  ⟨13694, .support (SupportBatch28.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok23 (by rfl) (by rfl))⟩,
  ⟨13695, .support (SupportBatch28.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok24 (by rfl) (by rfl))⟩,
  ⟨13696, .support (SupportBatch28.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok24 (by rfl) (by rfl))⟩,
  ⟨13697, .support (SupportBatch28.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok24 (by rfl) (by rfl))⟩,
  ⟨13698, .support (SupportBatch28.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok24 (by rfl) (by rfl))⟩,
  ⟨13702, .support (SupportBatch28.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok25 (by rfl) (by rfl))⟩,
  ⟨13704, .support (SupportBatch28.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok25 (by rfl) (by rfl))⟩,
  ⟨13712, .support (SupportBatch28.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok25 (by rfl) (by rfl))⟩,
  ⟨13713, .support (SupportBatch28.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok25 (by rfl) (by rfl))⟩,
  ⟨13714, .support (SupportBatch28.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok26 (by rfl) (by rfl))⟩,
  ⟨13715, .support (SupportBatch28.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok26 (by rfl) (by rfl))⟩,
  ⟨13717, .support (SupportBatch28.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok26 (by rfl) (by rfl))⟩,
  ⟨13719, .support (SupportBatch28.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok26 (by rfl) (by rfl))⟩,
  ⟨13720, .support (SupportBatch28.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok27 (by rfl) (by rfl))⟩,
  ⟨13721, .support (SupportBatch28.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok27 (by rfl) (by rfl))⟩,
  ⟨13724, .support (SupportBatch28.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok27 (by rfl) (by rfl))⟩,
  ⟨13727, .support (SupportBatch28.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok27 (by rfl) (by rfl))⟩,
  ⟨13728, .support (SupportBatch28.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok28 (by rfl) (by rfl))⟩,
  ⟨13729, .support (SupportBatch28.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok28 (by rfl) (by rfl))⟩,
  ⟨13730, .support (SupportBatch28.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok28 (by rfl) (by rfl))⟩,
  ⟨13731, .support (SupportBatch28.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok28 (by rfl) (by rfl))⟩,
  ⟨13732, .support (SupportBatch28.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok29 (by rfl) (by rfl))⟩,
  ⟨13734, .support (SupportBatch28.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok29 (by rfl) (by rfl))⟩,
  ⟨13736, .support (SupportBatch28.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok29 (by rfl) (by rfl))⟩,
  ⟨13739, .support (SupportBatch28.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok30 (by rfl) (by rfl))⟩,
  ⟨13742, .support (SupportBatch28.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok30 (by rfl) (by rfl))⟩,
  ⟨13746, .support (SupportBatch28.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok30 (by rfl) (by rfl))⟩,
  ⟨13747, .support (SupportBatch28.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok30 (by rfl) (by rfl))⟩,
  ⟨13748, .support (SupportBatch28.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok31 (by rfl) (by rfl))⟩,
  ⟨13749, .support (SupportBatch28.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok31 (by rfl) (by rfl))⟩,
  ⟨13750, .support (SupportBatch28.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok31 (by rfl) (by rfl))⟩,
  ⟨13751, .support (SupportBatch28.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok31 (by rfl) (by rfl))⟩,
  ⟨13752, .support (SupportBatch28.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok32 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block87.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block87.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes87
