module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block248
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch52

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes248
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨14252, .support (SupportBatch52.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok12 (by rfl) (by rfl))⟩,
  ⟨14254, .support (SupportBatch52.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok12 (by rfl) (by rfl))⟩,
  ⟨14258, .support (SupportBatch52.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok13 (by rfl) (by rfl))⟩,
  ⟨14259, .support (SupportBatch52.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok13 (by rfl) (by rfl))⟩,
  ⟨14260, .support (SupportBatch52.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok13 (by rfl) (by rfl))⟩,
  ⟨14262, .support (SupportBatch52.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok13 (by rfl) (by rfl))⟩,
  ⟨14263, .support (SupportBatch52.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok14 (by rfl) (by rfl))⟩,
  ⟨14264, .support (SupportBatch52.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok14 (by rfl) (by rfl))⟩,
  ⟨14266, .support (SupportBatch52.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok14 (by rfl) (by rfl))⟩,
  ⟨14267, .support (SupportBatch52.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok14 (by rfl) (by rfl))⟩,
  ⟨14268, .support (SupportBatch52.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok15 (by rfl) (by rfl))⟩,
  ⟨14270, .support (SupportBatch52.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok15 (by rfl) (by rfl))⟩,
  ⟨14271, .support (SupportBatch52.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok15 (by rfl) (by rfl))⟩,
  ⟨14272, .support (SupportBatch52.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok15 (by rfl) (by rfl))⟩,
  ⟨14282, .support (SupportBatch52.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok17 (by rfl) (by rfl))⟩,
  ⟨14286, .support (SupportBatch52.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok17 (by rfl) (by rfl))⟩,
  ⟨14294, .support (SupportBatch52.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok18 (by rfl) (by rfl))⟩,
  ⟨14295, .support (SupportBatch52.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok18 (by rfl) (by rfl))⟩,
  ⟨14297, .support (SupportBatch52.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok18 (by rfl) (by rfl))⟩,
  ⟨14298, .support (SupportBatch52.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok18 (by rfl) (by rfl))⟩,
  ⟨14301, .support (SupportBatch52.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok19 (by rfl) (by rfl))⟩,
  ⟨14303, .support (SupportBatch52.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok19 (by rfl) (by rfl))⟩,
  ⟨14307, .support (SupportBatch52.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok20 (by rfl) (by rfl))⟩,
  ⟨14308, .support (SupportBatch52.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok20 (by rfl) (by rfl))⟩,
  ⟨14309, .support (SupportBatch52.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok21 (by rfl) (by rfl))⟩,
  ⟨14311, .support (SupportBatch52.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok21 (by rfl) (by rfl))⟩,
  ⟨14315, .support (SupportBatch52.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok21 (by rfl) (by rfl))⟩,
  ⟨14317, .support (SupportBatch52.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok21 (by rfl) (by rfl))⟩,
  ⟨14327, .support (SupportBatch52.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok22 (by rfl) (by rfl))⟩,
  ⟨14329, .support (SupportBatch52.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok22 (by rfl) (by rfl))⟩,
  ⟨14330, .support (SupportBatch52.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok22 (by rfl) (by rfl))⟩,
  ⟨14332, .support (SupportBatch52.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok23 (by rfl) (by rfl))⟩,
  ⟨14336, .support (SupportBatch52.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok23 (by rfl) (by rfl))⟩,
  ⟨14338, .support (SupportBatch52.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok23 (by rfl) (by rfl))⟩,
  ⟨14343, .support (SupportBatch52.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block248.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block248.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes248
