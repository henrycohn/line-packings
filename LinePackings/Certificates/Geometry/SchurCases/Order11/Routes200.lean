module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block200
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch56

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes200
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨34825, .support (SupportBatch56.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok24 (by rfl) (by rfl))⟩,
  ⟨34827, .support (SupportBatch56.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok24 (by rfl) (by rfl))⟩,
  ⟨34829, .support (SupportBatch56.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok24 (by rfl) (by rfl))⟩,
  ⟨34834, .support (SupportBatch56.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok24 (by rfl) (by rfl))⟩,
  ⟨34835, .support (SupportBatch56.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok25 (by rfl) (by rfl))⟩,
  ⟨34837, .support (SupportBatch56.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok25 (by rfl) (by rfl))⟩,
  ⟨34844, .support (SupportBatch56.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok25 (by rfl) (by rfl))⟩,
  ⟨34846, .support (SupportBatch56.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok25 (by rfl) (by rfl))⟩,
  ⟨34847, .support (SupportBatch56.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok26 (by rfl) (by rfl))⟩,
  ⟨34853, .support (SupportBatch56.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok26 (by rfl) (by rfl))⟩,
  ⟨34857, .support (SupportBatch56.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok26 (by rfl) (by rfl))⟩,
  ⟨34863, .support (SupportBatch56.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok27 (by rfl) (by rfl))⟩,
  ⟨34866, .support (SupportBatch56.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok27 (by rfl) (by rfl))⟩,
  ⟨34867, .support (SupportBatch56.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok27 (by rfl) (by rfl))⟩,
  ⟨34875, .support (SupportBatch56.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok27 (by rfl) (by rfl))⟩,
  ⟨34879, .support (SupportBatch56.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok28 (by rfl) (by rfl))⟩,
  ⟨34881, .support (SupportBatch56.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok28 (by rfl) (by rfl))⟩,
  ⟨34883, .support (SupportBatch56.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok28 (by rfl) (by rfl))⟩,
  ⟨34885, .support (SupportBatch56.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok28 (by rfl) (by rfl))⟩,
  ⟨34893, .support (SupportBatch56.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok29 (by rfl) (by rfl))⟩,
  ⟨34895, .support (SupportBatch56.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok29 (by rfl) (by rfl))⟩,
  ⟨34899, .support (SupportBatch56.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok29 (by rfl) (by rfl))⟩,
  ⟨34904, .support (SupportBatch56.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok29 (by rfl) (by rfl))⟩,
  ⟨34912, .support (SupportBatch56.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok30 (by rfl) (by rfl))⟩,
  ⟨34914, .support (SupportBatch56.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok30 (by rfl) (by rfl))⟩,
  ⟨34915, .support (SupportBatch56.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok30 (by rfl) (by rfl))⟩,
  ⟨34916, .support (SupportBatch56.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok30 (by rfl) (by rfl))⟩,
  ⟨34917, .support (SupportBatch56.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok31 (by rfl) (by rfl))⟩,
  ⟨34923, .support (SupportBatch56.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok31 (by rfl) (by rfl))⟩,
  ⟨34926, .support (SupportBatch56.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok31 (by rfl) (by rfl))⟩,
  ⟨34932, .support (SupportBatch56.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok31 (by rfl) (by rfl))⟩,
  ⟨34936, .support (SupportBatch56.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok32 (by rfl) (by rfl))⟩,
  ⟨34937, .support (SupportBatch56.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok32 (by rfl) (by rfl))⟩,
  ⟨34939, .support (SupportBatch56.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok32 (by rfl) (by rfl))⟩,
  ⟨34940, .support (SupportBatch56.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok32 (by rfl) (by rfl))⟩,
  ⟨34941, .support (SupportBatch56.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok33 (by rfl) (by rfl))⟩,
  ⟨34945, .support (SupportBatch56.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok33 (by rfl) (by rfl))⟩,
  ⟨34948, .support (SupportBatch56.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok33 (by rfl) (by rfl))⟩,
  ⟨34949, .support (SupportBatch56.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok33 (by rfl) (by rfl))⟩,
  ⟨34951, .support (SupportBatch56.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok34 (by rfl) (by rfl))⟩,
  ⟨34978, .support (SupportBatch56.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok35 (by rfl) (by rfl))⟩,
  ⟨34984, .support (SupportBatch56.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok36 (by rfl) (by rfl))⟩,
  ⟨35000, .support (SupportBatch56.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok36 (by rfl) (by rfl))⟩,
  ⟨35005, .support (SupportBatch56.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok36 (by rfl) (by rfl))⟩,
  ⟨35010, .support (SupportBatch56.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok36 (by rfl) (by rfl))⟩,
  ⟨35022, .support (SupportBatch56.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok37 (by rfl) (by rfl))⟩,
  ⟨35023, .support (SupportBatch56.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok37 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block200.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block200.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes200
