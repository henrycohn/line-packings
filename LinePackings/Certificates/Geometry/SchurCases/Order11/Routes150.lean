module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block150
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch45

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes150
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨21708, .support (SupportBatch45.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok16 (by rfl) (by rfl))⟩,
  ⟨21709, .support (SupportBatch45.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok16 (by rfl) (by rfl))⟩,
  ⟨21710, .support (SupportBatch45.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok17 (by rfl) (by rfl))⟩,
  ⟨21712, .support (SupportBatch45.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok17 (by rfl) (by rfl))⟩,
  ⟨21724, .support (SupportBatch45.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok18 (by rfl) (by rfl))⟩,
  ⟨21726, .support (SupportBatch45.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok18 (by rfl) (by rfl))⟩,
  ⟨21728, .support (SupportBatch45.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok18 (by rfl) (by rfl))⟩,
  ⟨21733, .support (SupportBatch45.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok18 (by rfl) (by rfl))⟩,
  ⟨21742, .support (SupportBatch45.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok19 (by rfl) (by rfl))⟩,
  ⟨21743, .support (SupportBatch45.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok19 (by rfl) (by rfl))⟩,
  ⟨21744, .support (SupportBatch45.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok19 (by rfl) (by rfl))⟩,
  ⟨21745, .support (SupportBatch45.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok19 (by rfl) (by rfl))⟩,
  ⟨21748, .support (SupportBatch45.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok20 (by rfl) (by rfl))⟩,
  ⟨21761, .support (SupportBatch45.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok20 (by rfl) (by rfl))⟩,
  ⟨21765, .support (SupportBatch45.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok20 (by rfl) (by rfl))⟩,
  ⟨21767, .support (SupportBatch45.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok21 (by rfl) (by rfl))⟩,
  ⟨21799, .support (SupportBatch45.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok21 (by rfl) (by rfl))⟩,
  ⟨21808, .support (SupportBatch45.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok22 (by rfl) (by rfl))⟩,
  ⟨21818, .support (SupportBatch45.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok22 (by rfl) (by rfl))⟩,
  ⟨21820, .support (SupportBatch45.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok22 (by rfl) (by rfl))⟩,
  ⟨21821, .support (SupportBatch45.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok22 (by rfl) (by rfl))⟩,
  ⟨21822, .support (SupportBatch45.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok23 (by rfl) (by rfl))⟩,
  ⟨21833, .support (SupportBatch45.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok23 (by rfl) (by rfl))⟩,
  ⟨21834, .support (SupportBatch45.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok23 (by rfl) (by rfl))⟩,
  ⟨21839, .support (SupportBatch45.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok23 (by rfl) (by rfl))⟩,
  ⟨21840, .support (SupportBatch45.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok24 (by rfl) (by rfl))⟩,
  ⟨21841, .support (SupportBatch45.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok24 (by rfl) (by rfl))⟩,
  ⟨21842, .support (SupportBatch45.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok24 (by rfl) (by rfl))⟩,
  ⟨21843, .support (SupportBatch45.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok24 (by rfl) (by rfl))⟩,
  ⟨21844, .support (SupportBatch45.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok25 (by rfl) (by rfl))⟩,
  ⟨21846, .support (SupportBatch45.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok25 (by rfl) (by rfl))⟩,
  ⟨21847, .support (SupportBatch45.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok25 (by rfl) (by rfl))⟩,
  ⟨21848, .support (SupportBatch45.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok25 (by rfl) (by rfl))⟩,
  ⟨21853, .support (SupportBatch45.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok26 (by rfl) (by rfl))⟩,
  ⟨21858, .support (SupportBatch45.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok26 (by rfl) (by rfl))⟩,
  ⟨21890, .support (SupportBatch45.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok26 (by rfl) (by rfl))⟩,
  ⟨21894, .support (SupportBatch45.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok26 (by rfl) (by rfl))⟩,
  ⟨21900, .support (SupportBatch45.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok27 (by rfl) (by rfl))⟩,
  ⟨21901, .support (SupportBatch45.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok27 (by rfl) (by rfl))⟩,
  ⟨21902, .support (SupportBatch45.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok27 (by rfl) (by rfl))⟩,
  ⟨21903, .support (SupportBatch45.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok27 (by rfl) (by rfl))⟩,
  ⟨21909, .support (SupportBatch45.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok28 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block150.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block150.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes150
