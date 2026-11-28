module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block151
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch45

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes151
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨21911, .support (SupportBatch45.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok28 (by rfl) (by rfl))⟩,
  ⟨21913, .support (SupportBatch45.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok28 (by rfl) (by rfl))⟩,
  ⟨21917, .support (SupportBatch45.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok28 (by rfl) (by rfl))⟩,
  ⟨21919, .support (SupportBatch45.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok29 (by rfl) (by rfl))⟩,
  ⟨21921, .support (SupportBatch45.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok29 (by rfl) (by rfl))⟩,
  ⟨21924, .support (SupportBatch45.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok29 (by rfl) (by rfl))⟩,
  ⟨21925, .support (SupportBatch45.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok29 (by rfl) (by rfl))⟩,
  ⟨21926, .support (SupportBatch45.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok30 (by rfl) (by rfl))⟩,
  ⟨21928, .support (SupportBatch45.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok30 (by rfl) (by rfl))⟩,
  ⟨21942, .support (SupportBatch45.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok30 (by rfl) (by rfl))⟩,
  ⟨21943, .support (SupportBatch45.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok31 (by rfl) (by rfl))⟩,
  ⟨21944, .support (SupportBatch45.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok31 (by rfl) (by rfl))⟩,
  ⟨21945, .support (SupportBatch45.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok31 (by rfl) (by rfl))⟩,
  ⟨21948, .support (SupportBatch45.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok31 (by rfl) (by rfl))⟩,
  ⟨21949, .support (SupportBatch45.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok32 (by rfl) (by rfl))⟩,
  ⟨21950, .support (SupportBatch45.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok32 (by rfl) (by rfl))⟩,
  ⟨21952, .support (SupportBatch45.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok32 (by rfl) (by rfl))⟩,
  ⟨21955, .support (SupportBatch45.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok32 (by rfl) (by rfl))⟩,
  ⟨21964, .support (SupportBatch45.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok33 (by rfl) (by rfl))⟩,
  ⟨21965, .support (SupportBatch45.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok33 (by rfl) (by rfl))⟩,
  ⟨21967, .support (SupportBatch45.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok33 (by rfl) (by rfl))⟩,
  ⟨21991, .support (SupportBatch45.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok33 (by rfl) (by rfl))⟩,
  ⟨21992, .support (SupportBatch45.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok34 (by rfl) (by rfl))⟩,
  ⟨21994, .support (SupportBatch45.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok34 (by rfl) (by rfl))⟩,
  ⟨21995, .support (SupportBatch45.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok34 (by rfl) (by rfl))⟩,
  ⟨21996, .support (SupportBatch45.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok34 (by rfl) (by rfl))⟩,
  ⟨21997, .support (SupportBatch45.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok35 (by rfl) (by rfl))⟩,
  ⟨21998, .support (SupportBatch45.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok35 (by rfl) (by rfl))⟩,
  ⟨22000, .support (SupportBatch45.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok35 (by rfl) (by rfl))⟩,
  ⟨22001, .support (SupportBatch45.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok35 (by rfl) (by rfl))⟩,
  ⟨22003, .support (SupportBatch45.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok36 (by rfl) (by rfl))⟩,
  ⟨22004, .support (SupportBatch45.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok36 (by rfl) (by rfl))⟩,
  ⟨22006, .support (SupportBatch45.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok36 (by rfl) (by rfl))⟩,
  ⟨22007, .support (SupportBatch45.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok36 (by rfl) (by rfl))⟩,
  ⟨22008, .support (SupportBatch45.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok37 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block151.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block151.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes151
