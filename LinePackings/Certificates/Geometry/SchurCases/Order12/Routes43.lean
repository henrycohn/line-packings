module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block43
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch11

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes43
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨3247, .support (SupportBatch11.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok22 (by rfl) (by rfl))⟩,
  ⟨3249, .support (SupportBatch11.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok22 (by rfl) (by rfl))⟩,
  ⟨3250, .support (SupportBatch11.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok22 (by rfl) (by rfl))⟩,
  ⟨3251, .support (SupportBatch11.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok23 (by rfl) (by rfl))⟩,
  ⟨3252, .support (SupportBatch11.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok23 (by rfl) (by rfl))⟩,
  ⟨3253, .support (SupportBatch11.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok23 (by rfl) (by rfl))⟩,
  ⟨3254, .support (SupportBatch11.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok23 (by rfl) (by rfl))⟩,
  ⟨3255, .support (SupportBatch11.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok24 (by rfl) (by rfl))⟩,
  ⟨3256, .support (SupportBatch11.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok24 (by rfl) (by rfl))⟩,
  ⟨3259, .support (SupportBatch11.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok24 (by rfl) (by rfl))⟩,
  ⟨3260, .support (SupportBatch11.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok24 (by rfl) (by rfl))⟩,
  ⟨3261, .support (SupportBatch11.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok25 (by rfl) (by rfl))⟩,
  ⟨3263, .support (SupportBatch11.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok25 (by rfl) (by rfl))⟩,
  ⟨3267, .support (SupportBatch11.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok25 (by rfl) (by rfl))⟩,
  ⟨3268, .support (SupportBatch11.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok25 (by rfl) (by rfl))⟩,
  ⟨3269, .support (SupportBatch11.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok26 (by rfl) (by rfl))⟩,
  ⟨3270, .support (SupportBatch11.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok26 (by rfl) (by rfl))⟩,
  ⟨3271, .support (SupportBatch11.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok26 (by rfl) (by rfl))⟩,
  ⟨3272, .support (SupportBatch11.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok26 (by rfl) (by rfl))⟩,
  ⟨3273, .support (SupportBatch11.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok27 (by rfl) (by rfl))⟩,
  ⟨3275, .support (SupportBatch11.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok27 (by rfl) (by rfl))⟩,
  ⟨3277, .support (SupportBatch11.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok27 (by rfl) (by rfl))⟩,
  ⟨3278, .support (SupportBatch11.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok27 (by rfl) (by rfl))⟩,
  ⟨3280, .support (SupportBatch11.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok28 (by rfl) (by rfl))⟩,
  ⟨3281, .support (SupportBatch11.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok28 (by rfl) (by rfl))⟩,
  ⟨3282, .support (SupportBatch11.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok28 (by rfl) (by rfl))⟩,
  ⟨3283, .support (SupportBatch11.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok28 (by rfl) (by rfl))⟩,
  ⟨3284, .support (SupportBatch11.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok29 (by rfl) (by rfl))⟩,
  ⟨3285, .support (SupportBatch11.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok29 (by rfl) (by rfl))⟩,
  ⟨3287, .support (SupportBatch11.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok29 (by rfl) (by rfl))⟩,
  ⟨3288, .support (SupportBatch11.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok29 (by rfl) (by rfl))⟩,
  ⟨3290, .support (SupportBatch11.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok30 (by rfl) (by rfl))⟩,
  ⟨3291, .support (SupportBatch11.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok30 (by rfl) (by rfl))⟩,
  ⟨3296, .support (SupportBatch11.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok30 (by rfl) (by rfl))⟩,
  ⟨3297, .support (SupportBatch11.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok30 (by rfl) (by rfl))⟩,
  ⟨3299, .support (SupportBatch11.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok31 (by rfl) (by rfl))⟩,
  ⟨3300, .support (SupportBatch11.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok31 (by rfl) (by rfl))⟩,
  ⟨3302, .support (SupportBatch11.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok31 (by rfl) (by rfl))⟩,
  ⟨3303, .support (SupportBatch11.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok31 (by rfl) (by rfl))⟩,
  ⟨3305, .support (SupportBatch11.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok32 (by rfl) (by rfl))⟩,
  ⟨3306, .support (SupportBatch11.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok32 (by rfl) (by rfl))⟩,
  ⟨3307, .support (SupportBatch11.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok32 (by rfl) (by rfl))⟩,
  ⟨3308, .support (SupportBatch11.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok33 (by rfl) (by rfl))⟩,
  ⟨3311, .support (SupportBatch11.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok33 (by rfl) (by rfl))⟩,
  ⟨3312, .support (SupportBatch11.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok33 (by rfl) (by rfl))⟩,
  ⟨3313, .support (SupportBatch11.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok33 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block43.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block43.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes43
