module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block181
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch39

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes181
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10845, .support (SupportBatch39.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok27 (by rfl) (by rfl))⟩,
  ⟨10847, .support (SupportBatch39.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok27 (by rfl) (by rfl))⟩,
  ⟨10848, .support (SupportBatch39.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok27 (by rfl) (by rfl))⟩,
  ⟨10849, .support (SupportBatch39.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok27 (by rfl) (by rfl))⟩,
  ⟨10853, .support (SupportBatch39.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok28 (by rfl) (by rfl))⟩,
  ⟨10857, .support (SupportBatch39.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok28 (by rfl) (by rfl))⟩,
  ⟨10862, .support (SupportBatch39.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok28 (by rfl) (by rfl))⟩,
  ⟨10864, .support (SupportBatch39.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok28 (by rfl) (by rfl))⟩,
  ⟨10865, .support (SupportBatch39.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok29 (by rfl) (by rfl))⟩,
  ⟨10866, .support (SupportBatch39.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok29 (by rfl) (by rfl))⟩,
  ⟨10867, .support (SupportBatch39.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok29 (by rfl) (by rfl))⟩,
  ⟨10868, .support (SupportBatch39.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok29 (by rfl) (by rfl))⟩,
  ⟨10869, .support (SupportBatch39.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok30 (by rfl) (by rfl))⟩,
  ⟨10873, .support (SupportBatch39.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok30 (by rfl) (by rfl))⟩,
  ⟨10874, .support (SupportBatch39.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok30 (by rfl) (by rfl))⟩,
  ⟨10876, .support (SupportBatch39.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok30 (by rfl) (by rfl))⟩,
  ⟨10878, .support (SupportBatch39.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok31 (by rfl) (by rfl))⟩,
  ⟨10879, .support (SupportBatch39.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok31 (by rfl) (by rfl))⟩,
  ⟨10881, .support (SupportBatch39.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok31 (by rfl) (by rfl))⟩,
  ⟨10882, .support (SupportBatch39.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok31 (by rfl) (by rfl))⟩,
  ⟨10884, .support (SupportBatch39.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok32 (by rfl) (by rfl))⟩,
  ⟨10885, .support (SupportBatch39.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok32 (by rfl) (by rfl))⟩,
  ⟨10886, .support (SupportBatch39.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok32 (by rfl) (by rfl))⟩,
  ⟨10887, .support (SupportBatch39.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok32 (by rfl) (by rfl))⟩,
  ⟨10889, .support (SupportBatch39.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok33 (by rfl) (by rfl))⟩,
  ⟨10890, .support (SupportBatch39.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok33 (by rfl) (by rfl))⟩,
  ⟨10891, .support (SupportBatch39.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok33 (by rfl) (by rfl))⟩,
  ⟨10892, .support (SupportBatch39.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok33 (by rfl) (by rfl))⟩,
  ⟨10893, .support (SupportBatch39.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok34 (by rfl) (by rfl))⟩,
  ⟨10894, .support (SupportBatch39.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok34 (by rfl) (by rfl))⟩,
  ⟨10896, .support (SupportBatch39.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok34 (by rfl) (by rfl))⟩,
  ⟨10897, .support (SupportBatch39.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok34 (by rfl) (by rfl))⟩,
  ⟨10898, .support (SupportBatch39.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok35 (by rfl) (by rfl))⟩,
  ⟨10899, .support (SupportBatch39.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok35 (by rfl) (by rfl))⟩,
  ⟨10900, .support (SupportBatch39.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok35 (by rfl) (by rfl))⟩,
  ⟨10901, .support (SupportBatch39.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok35 (by rfl) (by rfl))⟩,
  ⟨10902, .support (SupportBatch39.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok36 (by rfl) (by rfl))⟩,
  ⟨10903, .support (SupportBatch39.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok36 (by rfl) (by rfl))⟩,
  ⟨10904, .support (SupportBatch39.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok36 (by rfl) (by rfl))⟩,
  ⟨10905, .support (SupportBatch39.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok36 (by rfl) (by rfl))⟩,
  ⟨10906, .support (SupportBatch39.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok37 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block181.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block181.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes181
