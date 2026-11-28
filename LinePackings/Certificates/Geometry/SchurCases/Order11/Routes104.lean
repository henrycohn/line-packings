module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block104
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch33

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes104
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨15725, .support (SupportBatch33.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok21 (by rfl) (by rfl))⟩,
  ⟨15726, .support (SupportBatch33.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok22 (by rfl) (by rfl))⟩,
  ⟨15728, .support (SupportBatch33.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok22 (by rfl) (by rfl))⟩,
  ⟨15734, .support (SupportBatch33.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok22 (by rfl) (by rfl))⟩,
  ⟨15737, .support (SupportBatch33.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok22 (by rfl) (by rfl))⟩,
  ⟨15741, .support (SupportBatch33.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok23 (by rfl) (by rfl))⟩,
  ⟨15742, .support (SupportBatch33.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok23 (by rfl) (by rfl))⟩,
  ⟨15743, .support (SupportBatch33.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok23 (by rfl) (by rfl))⟩,
  ⟨15744, .support (SupportBatch33.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok23 (by rfl) (by rfl))⟩,
  ⟨15745, .support (SupportBatch33.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok24 (by rfl) (by rfl))⟩,
  ⟨15746, .support (SupportBatch33.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok24 (by rfl) (by rfl))⟩,
  ⟨15747, .support (SupportBatch33.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok24 (by rfl) (by rfl))⟩,
  ⟨15748, .support (SupportBatch33.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok24 (by rfl) (by rfl))⟩,
  ⟨15749, .support (SupportBatch33.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok25 (by rfl) (by rfl))⟩,
  ⟨15750, .support (SupportBatch33.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok25 (by rfl) (by rfl))⟩,
  ⟨15751, .support (SupportBatch33.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok25 (by rfl) (by rfl))⟩,
  ⟨15752, .support (SupportBatch33.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok25 (by rfl) (by rfl))⟩,
  ⟨15753, .support (SupportBatch33.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok26 (by rfl) (by rfl))⟩,
  ⟨15754, .support (SupportBatch33.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok26 (by rfl) (by rfl))⟩,
  ⟨15755, .support (SupportBatch33.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok26 (by rfl) (by rfl))⟩,
  ⟨15756, .support (SupportBatch33.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok26 (by rfl) (by rfl))⟩,
  ⟨15757, .support (SupportBatch33.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok27 (by rfl) (by rfl))⟩,
  ⟨15758, .support (SupportBatch33.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok27 (by rfl) (by rfl))⟩,
  ⟨15759, .support (SupportBatch33.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok27 (by rfl) (by rfl))⟩,
  ⟨15760, .support (SupportBatch33.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok27 (by rfl) (by rfl))⟩,
  ⟨15763, .support (SupportBatch33.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok28 (by rfl) (by rfl))⟩,
  ⟨15765, .support (SupportBatch33.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok28 (by rfl) (by rfl))⟩,
  ⟨15766, .support (SupportBatch33.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok28 (by rfl) (by rfl))⟩,
  ⟨15767, .support (SupportBatch33.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok28 (by rfl) (by rfl))⟩,
  ⟨15769, .support (SupportBatch33.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok29 (by rfl) (by rfl))⟩,
  ⟨15770, .support (SupportBatch33.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok29 (by rfl) (by rfl))⟩,
  ⟨15772, .support (SupportBatch33.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok29 (by rfl) (by rfl))⟩,
  ⟨15774, .support (SupportBatch33.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok29 (by rfl) (by rfl))⟩,
  ⟨15775, .support (SupportBatch33.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok30 (by rfl) (by rfl))⟩,
  ⟨15776, .support (SupportBatch33.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok30 (by rfl) (by rfl))⟩,
  ⟨15778, .support (SupportBatch33.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok30 (by rfl) (by rfl))⟩,
  ⟨15779, .support (SupportBatch33.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok30 (by rfl) (by rfl))⟩,
  ⟨15780, .support (SupportBatch33.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok31 (by rfl) (by rfl))⟩,
  ⟨15782, .support (SupportBatch33.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok31 (by rfl) (by rfl))⟩,
  ⟨15783, .support (SupportBatch33.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok31 (by rfl) (by rfl))⟩,
  ⟨15784, .support (SupportBatch33.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok31 (by rfl) (by rfl))⟩,
  ⟨15785, .support (SupportBatch33.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok32 (by rfl) (by rfl))⟩,
  ⟨15786, .support (SupportBatch33.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok32 (by rfl) (by rfl))⟩,
  ⟨15787, .support (SupportBatch33.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok32 (by rfl) (by rfl))⟩,
  ⟨15788, .support (SupportBatch33.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok32 (by rfl) (by rfl))⟩,
  ⟨15789, .support (SupportBatch33.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok33 (by rfl) (by rfl))⟩,
  ⟨15790, .support (SupportBatch33.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok33 (by rfl) (by rfl))⟩,
  ⟨15793, .support (SupportBatch33.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok33 (by rfl) (by rfl))⟩,
  ⟨15795, .support (SupportBatch33.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok34 (by rfl) (by rfl))⟩,
  ⟨15796, .support (SupportBatch33.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok34 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block104.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block104.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes104
