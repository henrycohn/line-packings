module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block46
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch12

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes46
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨3516, .support (SupportBatch12.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok13 (by rfl) (by rfl))⟩,
  ⟨3522, .support (SupportBatch12.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok13 (by rfl) (by rfl))⟩,
  ⟨3523, .support (SupportBatch12.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok13 (by rfl) (by rfl))⟩,
  ⟨3524, .support (SupportBatch12.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok13 (by rfl) (by rfl))⟩,
  ⟨3525, .support (SupportBatch12.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok14 (by rfl) (by rfl))⟩,
  ⟨3527, .support (SupportBatch12.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok14 (by rfl) (by rfl))⟩,
  ⟨3528, .support (SupportBatch12.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok14 (by rfl) (by rfl))⟩,
  ⟨3529, .support (SupportBatch12.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok14 (by rfl) (by rfl))⟩,
  ⟨3531, .support (SupportBatch12.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok15 (by rfl) (by rfl))⟩,
  ⟨3532, .support (SupportBatch12.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok15 (by rfl) (by rfl))⟩,
  ⟨3533, .support (SupportBatch12.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok15 (by rfl) (by rfl))⟩,
  ⟨3534, .support (SupportBatch12.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok15 (by rfl) (by rfl))⟩,
  ⟨3535, .support (SupportBatch12.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok16 (by rfl) (by rfl))⟩,
  ⟨3536, .support (SupportBatch12.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok16 (by rfl) (by rfl))⟩,
  ⟨3537, .support (SupportBatch12.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok16 (by rfl) (by rfl))⟩,
  ⟨3539, .support (SupportBatch12.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok16 (by rfl) (by rfl))⟩,
  ⟨3540, .support (SupportBatch12.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok17 (by rfl) (by rfl))⟩,
  ⟨3545, .support (SupportBatch12.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok17 (by rfl) (by rfl))⟩,
  ⟨3547, .support (SupportBatch12.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok17 (by rfl) (by rfl))⟩,
  ⟨3548, .support (SupportBatch12.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok17 (by rfl) (by rfl))⟩,
  ⟨3549, .support (SupportBatch12.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok18 (by rfl) (by rfl))⟩,
  ⟨3551, .support (SupportBatch12.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok18 (by rfl) (by rfl))⟩,
  ⟨3553, .support (SupportBatch12.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok18 (by rfl) (by rfl))⟩,
  ⟨3554, .support (SupportBatch12.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok19 (by rfl) (by rfl))⟩,
  ⟨3555, .support (SupportBatch12.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok19 (by rfl) (by rfl))⟩,
  ⟨3556, .support (SupportBatch12.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok19 (by rfl) (by rfl))⟩,
  ⟨3557, .support (SupportBatch12.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok19 (by rfl) (by rfl))⟩,
  ⟨3558, .support (SupportBatch12.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok20 (by rfl) (by rfl))⟩,
  ⟨3559, .support (SupportBatch12.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok20 (by rfl) (by rfl))⟩,
  ⟨3562, .support (SupportBatch12.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok20 (by rfl) (by rfl))⟩,
  ⟨3563, .support (SupportBatch12.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok20 (by rfl) (by rfl))⟩,
  ⟨3565, .support (SupportBatch12.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok21 (by rfl) (by rfl))⟩,
  ⟨3566, .support (SupportBatch12.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok21 (by rfl) (by rfl))⟩,
  ⟨3567, .support (SupportBatch12.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok21 (by rfl) (by rfl))⟩,
  ⟨3569, .support (SupportBatch12.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok21 (by rfl) (by rfl))⟩,
  ⟨3570, .support (SupportBatch12.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok22 (by rfl) (by rfl))⟩,
  ⟨3571, .support (SupportBatch12.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok22 (by rfl) (by rfl))⟩,
  ⟨3572, .support (SupportBatch12.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok22 (by rfl) (by rfl))⟩,
  ⟨3573, .support (SupportBatch12.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok22 (by rfl) (by rfl))⟩,
  ⟨3574, .support (SupportBatch12.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok23 (by rfl) (by rfl))⟩,
  ⟨3575, .support (SupportBatch12.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok23 (by rfl) (by rfl))⟩,
  ⟨3577, .support (SupportBatch12.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok23 (by rfl) (by rfl))⟩,
  ⟨3579, .support (SupportBatch12.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok23 (by rfl) (by rfl))⟩,
  ⟨3580, .support (SupportBatch12.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok24 (by rfl) (by rfl))⟩,
  ⟨3595, .support (SupportBatch12.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok24 (by rfl) (by rfl))⟩,
  ⟨3597, .support (SupportBatch12.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok24 (by rfl) (by rfl))⟩,
  ⟨3603, .support (SupportBatch12.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok24 (by rfl) (by rfl))⟩,
  ⟨3608, .support (SupportBatch12.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok25 (by rfl) (by rfl))⟩,
  ⟨3615, .support (SupportBatch12.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok25 (by rfl) (by rfl))⟩,
  ⟨3616, .support (SupportBatch12.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok25 (by rfl) (by rfl))⟩,
  ⟨3617, .support (SupportBatch12.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok25 (by rfl) (by rfl))⟩,
  ⟨3619, .support (SupportBatch12.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok26 (by rfl) (by rfl))⟩,
  ⟨3621, .support (SupportBatch12.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok26 (by rfl) (by rfl))⟩,
  ⟨3623, .support (SupportBatch12.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok26 (by rfl) (by rfl))⟩,
  ⟨3624, .support (SupportBatch12.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok26 (by rfl) (by rfl))⟩,
  ⟨3626, .support (SupportBatch12.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok27 (by rfl) (by rfl))⟩,
  ⟨3628, .support (SupportBatch12.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok27 (by rfl) (by rfl))⟩,
  ⟨3630, .support (SupportBatch12.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok27 (by rfl) (by rfl))⟩,
  ⟨3631, .support (SupportBatch12.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok27 (by rfl) (by rfl))⟩,
  ⟨3632, .support (SupportBatch12.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok28 (by rfl) (by rfl))⟩,
  ⟨3633, .support (SupportBatch12.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok28 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block46.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block46.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes46
