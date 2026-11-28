module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block16
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch6

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes16
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨3371, .support (SupportBatch6.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok13 (by rfl) (by rfl))⟩,
  ⟨3372, .support (SupportBatch6.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok14 (by rfl) (by rfl))⟩,
  ⟨3373, .support (SupportBatch6.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok14 (by rfl) (by rfl))⟩,
  ⟨3374, .support (SupportBatch6.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok14 (by rfl) (by rfl))⟩,
  ⟨3375, .support (SupportBatch6.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok14 (by rfl) (by rfl))⟩,
  ⟨3376, .support (SupportBatch6.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok15 (by rfl) (by rfl))⟩,
  ⟨3377, .support (SupportBatch6.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok15 (by rfl) (by rfl))⟩,
  ⟨3378, .support (SupportBatch6.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok15 (by rfl) (by rfl))⟩,
  ⟨3379, .support (SupportBatch6.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok15 (by rfl) (by rfl))⟩,
  ⟨3380, .support (SupportBatch6.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok16 (by rfl) (by rfl))⟩,
  ⟨3381, .support (SupportBatch6.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok16 (by rfl) (by rfl))⟩,
  ⟨3382, .support (SupportBatch6.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok16 (by rfl) (by rfl))⟩,
  ⟨3383, .support (SupportBatch6.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok16 (by rfl) (by rfl))⟩,
  ⟨3384, .support (SupportBatch6.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok17 (by rfl) (by rfl))⟩,
  ⟨3385, .support (SupportBatch6.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok17 (by rfl) (by rfl))⟩,
  ⟨3386, .support (SupportBatch6.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok17 (by rfl) (by rfl))⟩,
  ⟨3387, .support (SupportBatch6.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok17 (by rfl) (by rfl))⟩,
  ⟨3388, .support (SupportBatch6.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok18 (by rfl) (by rfl))⟩,
  ⟨3389, .support (SupportBatch6.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok18 (by rfl) (by rfl))⟩,
  ⟨3390, .support (SupportBatch6.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok18 (by rfl) (by rfl))⟩,
  ⟨3391, .support (SupportBatch6.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok18 (by rfl) (by rfl))⟩,
  ⟨3392, .support (SupportBatch6.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok19 (by rfl) (by rfl))⟩,
  ⟨3393, .support (SupportBatch6.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok19 (by rfl) (by rfl))⟩,
  ⟨3395, .support (SupportBatch6.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok19 (by rfl) (by rfl))⟩,
  ⟨3396, .support (SupportBatch6.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok19 (by rfl) (by rfl))⟩,
  ⟨3397, .support (SupportBatch6.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok20 (by rfl) (by rfl))⟩,
  ⟨3398, .support (SupportBatch6.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok20 (by rfl) (by rfl))⟩,
  ⟨3403, .support (SupportBatch6.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok20 (by rfl) (by rfl))⟩,
  ⟨3404, .support (SupportBatch6.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok20 (by rfl) (by rfl))⟩,
  ⟨3405, .support (SupportBatch6.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok21 (by rfl) (by rfl))⟩,
  ⟨3406, .support (SupportBatch6.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok21 (by rfl) (by rfl))⟩,
  ⟨3407, .support (SupportBatch6.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok21 (by rfl) (by rfl))⟩,
  ⟨3408, .support (SupportBatch6.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok21 (by rfl) (by rfl))⟩,
  ⟨3409, .support (SupportBatch6.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok22 (by rfl) (by rfl))⟩,
  ⟨3411, .support (SupportBatch6.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok22 (by rfl) (by rfl))⟩,
  ⟨3412, .support (SupportBatch6.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok22 (by rfl) (by rfl))⟩,
  ⟨3413, .support (SupportBatch6.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok22 (by rfl) (by rfl))⟩,
  ⟨3414, .support (SupportBatch6.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok23 (by rfl) (by rfl))⟩,
  ⟨3415, .support (SupportBatch6.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok23 (by rfl) (by rfl))⟩,
  ⟨3416, .support (SupportBatch6.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok23 (by rfl) (by rfl))⟩,
  ⟨3417, .support (SupportBatch6.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok23 (by rfl) (by rfl))⟩,
  ⟨3418, .support (SupportBatch6.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok24 (by rfl) (by rfl))⟩,
  ⟨3419, .support (SupportBatch6.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok24 (by rfl) (by rfl))⟩,
  ⟨3420, .support (SupportBatch6.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok24 (by rfl) (by rfl))⟩,
  ⟨3421, .support (SupportBatch6.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok24 (by rfl) (by rfl))⟩,
  ⟨3422, .support (SupportBatch6.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok25 (by rfl) (by rfl))⟩,
  ⟨3423, .support (SupportBatch6.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok25 (by rfl) (by rfl))⟩,
  ⟨3424, .support (SupportBatch6.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok25 (by rfl) (by rfl))⟩,
  ⟨3425, .support (SupportBatch6.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok25 (by rfl) (by rfl))⟩,
  ⟨3426, .support (SupportBatch6.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok26 (by rfl) (by rfl))⟩,
  ⟨3427, .support (SupportBatch6.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok26 (by rfl) (by rfl))⟩,
  ⟨3428, .support (SupportBatch6.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok26 (by rfl) (by rfl))⟩,
  ⟨3429, .support (SupportBatch6.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok26 (by rfl) (by rfl))⟩,
  ⟨3430, .support (SupportBatch6.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok27 (by rfl) (by rfl))⟩,
  ⟨3431, .support (SupportBatch6.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok27 (by rfl) (by rfl))⟩,
  ⟨3433, .support (SupportBatch6.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok27 (by rfl) (by rfl))⟩,
  ⟨3434, .support (SupportBatch6.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok27 (by rfl) (by rfl))⟩,
  ⟨3435, .support (SupportBatch6.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok28 (by rfl) (by rfl))⟩,
  ⟨3436, .support (SupportBatch6.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok28 (by rfl) (by rfl))⟩,
  ⟨3437, .support (SupportBatch6.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok28 (by rfl) (by rfl))⟩,
  ⟨3438, .support (SupportBatch6.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok28 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block16.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block16.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes16
