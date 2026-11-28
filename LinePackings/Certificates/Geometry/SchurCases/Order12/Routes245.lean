module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block245
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch51

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes245
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨14019, .support (SupportBatch51.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok28 (by rfl) (by rfl))⟩,
  ⟨14020, .support (SupportBatch51.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok28 (by rfl) (by rfl))⟩,
  ⟨14021, .support (SupportBatch51.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok29 (by rfl) (by rfl))⟩,
  ⟨14029, .support (SupportBatch51.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok30 (by rfl) (by rfl))⟩,
  ⟨14032, .support (SupportBatch51.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok30 (by rfl) (by rfl))⟩,
  ⟨14033, .support (SupportBatch51.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok31 (by rfl) (by rfl))⟩,
  ⟨14041, .support (SupportBatch51.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok31 (by rfl) (by rfl))⟩,
  ⟨14043, .support (SupportBatch51.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok31 (by rfl) (by rfl))⟩,
  ⟨14047, .support (SupportBatch51.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok32 (by rfl) (by rfl))⟩,
  ⟨14050, .support (SupportBatch51.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok32 (by rfl) (by rfl))⟩,
  ⟨14054, .support (SupportBatch51.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok33 (by rfl) (by rfl))⟩,
  ⟨14056, .support (SupportBatch51.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok33 (by rfl) (by rfl))⟩,
  ⟨14058, .support (SupportBatch51.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok33 (by rfl) (by rfl))⟩,
  ⟨14060, .support (SupportBatch51.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok34 (by rfl) (by rfl))⟩,
  ⟨14061, .support (SupportBatch51.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok34 (by rfl) (by rfl))⟩,
  ⟨14062, .support (SupportBatch51.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok34 (by rfl) (by rfl))⟩,
  ⟨14063, .support (SupportBatch51.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok35 (by rfl) (by rfl))⟩,
  ⟨14064, .support (SupportBatch51.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok35 (by rfl) (by rfl))⟩,
  ⟨14065, .support (SupportBatch51.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok35 (by rfl) (by rfl))⟩,
  ⟨14066, .support (SupportBatch51.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok35 (by rfl) (by rfl))⟩,
  ⟨14067, .support (SupportBatch51.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok36 (by rfl) (by rfl))⟩,
  ⟨14068, .support (SupportBatch51.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok36 (by rfl) (by rfl))⟩,
  ⟨14069, .support (SupportBatch51.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok36 (by rfl) (by rfl))⟩,
  ⟨14070, .support (SupportBatch51.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok36 (by rfl) (by rfl))⟩,
  ⟨14071, .support (SupportBatch51.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok37 (by rfl) (by rfl))⟩,
  ⟨14072, .support (SupportBatch51.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok37 (by rfl) (by rfl))⟩,
  ⟨14073, .support (SupportBatch51.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok37 (by rfl) (by rfl))⟩,
  ⟨14077, .support (SupportBatch51.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok38 (by rfl) (by rfl))⟩,
  ⟨14078, .support (SupportBatch51.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok38 (by rfl) (by rfl))⟩,
  ⟨14079, .support (SupportBatch51.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok38 (by rfl) (by rfl))⟩,
  ⟨14080, .support (SupportBatch51.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok39 (by rfl) (by rfl))⟩,
  ⟨14082, .support (SupportBatch51.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok39 (by rfl) (by rfl))⟩,
  ⟨14083, .support (SupportBatch51.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok39 (by rfl) (by rfl))⟩,
  ⟨14084, .support (SupportBatch51.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok39 (by rfl) (by rfl))⟩,
  ⟨14086, .support (SupportBatch51.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok40 (by rfl) (by rfl))⟩,
  ⟨14087, .support (SupportBatch51.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok40 (by rfl) (by rfl))⟩,
  ⟨14088, .support (SupportBatch51.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok40 (by rfl) (by rfl))⟩,
  ⟨14090, .support (SupportBatch51.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok41 (by rfl) (by rfl))⟩,
  ⟨14091, .support (SupportBatch51.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok41 (by rfl) (by rfl))⟩,
  ⟨14092, .support (SupportBatch51.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok41 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block245.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block245.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes245
