module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block193
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch54

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes193
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨32434, .support (SupportBatch54.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok18 (by rfl) (by rfl))⟩,
  ⟨32441, .support (SupportBatch54.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok18 (by rfl) (by rfl))⟩,
  ⟨32448, .support (SupportBatch54.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok18 (by rfl) (by rfl))⟩,
  ⟨32450, .support (SupportBatch54.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok18 (by rfl) (by rfl))⟩,
  ⟨32453, .support (SupportBatch54.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok19 (by rfl) (by rfl))⟩,
  ⟨32470, .support (SupportBatch54.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok19 (by rfl) (by rfl))⟩,
  ⟨32553, .support (SupportBatch54.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok20 (by rfl) (by rfl))⟩,
  ⟨32562, .support (SupportBatch54.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok20 (by rfl) (by rfl))⟩,
  ⟨32596, .support (SupportBatch54.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok20 (by rfl) (by rfl))⟩,
  ⟨32606, .support (SupportBatch54.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok21 (by rfl) (by rfl))⟩,
  ⟨32608, .support (SupportBatch54.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok21 (by rfl) (by rfl))⟩,
  ⟨32612, .support (SupportBatch54.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok21 (by rfl) (by rfl))⟩,
  ⟨32613, .support (SupportBatch54.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok22 (by rfl) (by rfl))⟩,
  ⟨32614, .support (SupportBatch54.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok22 (by rfl) (by rfl))⟩,
  ⟨32680, .support (SupportBatch54.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok22 (by rfl) (by rfl))⟩,
  ⟨32713, .support (SupportBatch54.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok22 (by rfl) (by rfl))⟩,
  ⟨32724, .support (SupportBatch54.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok23 (by rfl) (by rfl))⟩,
  ⟨32735, .support (SupportBatch54.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok23 (by rfl) (by rfl))⟩,
  ⟨32738, .support (SupportBatch54.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok23 (by rfl) (by rfl))⟩,
  ⟨32748, .support (SupportBatch54.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok23 (by rfl) (by rfl))⟩,
  ⟨32758, .support (SupportBatch54.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok24 (by rfl) (by rfl))⟩,
  ⟨32768, .support (SupportBatch54.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok24 (by rfl) (by rfl))⟩,
  ⟨32778, .support (SupportBatch54.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok24 (by rfl) (by rfl))⟩,
  ⟨32788, .support (SupportBatch54.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok24 (by rfl) (by rfl))⟩,
  ⟨32793, .support (SupportBatch54.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok25 (by rfl) (by rfl))⟩,
  ⟨32803, .support (SupportBatch54.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok25 (by rfl) (by rfl))⟩,
  ⟨32805, .support (SupportBatch54.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok25 (by rfl) (by rfl))⟩,
  ⟨32807, .support (SupportBatch54.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok25 (by rfl) (by rfl))⟩,
  ⟨32809, .support (SupportBatch54.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok26 (by rfl) (by rfl))⟩,
  ⟨32814, .support (SupportBatch54.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok26 (by rfl) (by rfl))⟩,
  ⟨32815, .support (SupportBatch54.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok26 (by rfl) (by rfl))⟩,
  ⟨32817, .support (SupportBatch54.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok26 (by rfl) (by rfl))⟩,
  ⟨32820, .support (SupportBatch54.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok27 (by rfl) (by rfl))⟩,
  ⟨32821, .support (SupportBatch54.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok27 (by rfl) (by rfl))⟩,
  ⟨32823, .support (SupportBatch54.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok27 (by rfl) (by rfl))⟩,
  ⟨32824, .support (SupportBatch54.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok27 (by rfl) (by rfl))⟩,
  ⟨32828, .support (SupportBatch54.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok28 (by rfl) (by rfl))⟩,
  ⟨32889, .support (SupportBatch54.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok29 (by rfl) (by rfl))⟩,
  ⟨32891, .support (SupportBatch54.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok30 (by rfl) (by rfl))⟩,
  ⟨32914, .support (SupportBatch54.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok30 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block193.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block193.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes193
