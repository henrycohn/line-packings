module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block196
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch55

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes196
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨33900, .support (SupportBatch55.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok15 (by rfl) (by rfl))⟩,
  ⟨33902, .support (SupportBatch55.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok15 (by rfl) (by rfl))⟩,
  ⟨33903, .support (SupportBatch55.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok15 (by rfl) (by rfl))⟩,
  ⟨33905, .support (SupportBatch55.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok16 (by rfl) (by rfl))⟩,
  ⟨33915, .support (SupportBatch55.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok16 (by rfl) (by rfl))⟩,
  ⟨33924, .support (SupportBatch55.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok16 (by rfl) (by rfl))⟩,
  ⟨33934, .support (SupportBatch55.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok16 (by rfl) (by rfl))⟩,
  ⟨33944, .support (SupportBatch55.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok17 (by rfl) (by rfl))⟩,
  ⟨33946, .support (SupportBatch55.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok17 (by rfl) (by rfl))⟩,
  ⟨33949, .support (SupportBatch55.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok18 (by rfl) (by rfl))⟩,
  ⟨33951, .support (SupportBatch55.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok18 (by rfl) (by rfl))⟩,
  ⟨33953, .support (SupportBatch55.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok18 (by rfl) (by rfl))⟩,
  ⟨33956, .support (SupportBatch55.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok18 (by rfl) (by rfl))⟩,
  ⟨33959, .support (SupportBatch55.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok19 (by rfl) (by rfl))⟩,
  ⟨33974, .support (SupportBatch55.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok19 (by rfl) (by rfl))⟩,
  ⟨33990, .support (SupportBatch55.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok20 (by rfl) (by rfl))⟩,
  ⟨34002, .support (SupportBatch55.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok20 (by rfl) (by rfl))⟩,
  ⟨34011, .support (SupportBatch55.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok21 (by rfl) (by rfl))⟩,
  ⟨34027, .support (SupportBatch55.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok21 (by rfl) (by rfl))⟩,
  ⟨34031, .support (SupportBatch55.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok22 (by rfl) (by rfl))⟩,
  ⟨34033, .support (SupportBatch55.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok22 (by rfl) (by rfl))⟩,
  ⟨34042, .support (SupportBatch55.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok22 (by rfl) (by rfl))⟩,
  ⟨34050, .support (SupportBatch55.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok22 (by rfl) (by rfl))⟩,
  ⟨34065, .support (SupportBatch55.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok23 (by rfl) (by rfl))⟩,
  ⟨34079, .support (SupportBatch55.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok23 (by rfl) (by rfl))⟩,
  ⟨34109, .support (SupportBatch55.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok26 (by rfl) (by rfl))⟩,
  ⟨34124, .support (SupportBatch55.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok26 (by rfl) (by rfl))⟩,
  ⟨34194, .support (SupportBatch55.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok27 (by rfl) (by rfl))⟩,
  ⟨34195, .support (SupportBatch55.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok27 (by rfl) (by rfl))⟩,
  ⟨34199, .support (SupportBatch55.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok28 (by rfl) (by rfl))⟩,
  ⟨34225, .support (SupportBatch55.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok28 (by rfl) (by rfl))⟩,
  ⟨34234, .support (SupportBatch55.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok29 (by rfl) (by rfl))⟩,
  ⟨34258, .support (SupportBatch55.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok29 (by rfl) (by rfl))⟩,
  ⟨34259, .support (SupportBatch55.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok29 (by rfl) (by rfl))⟩,
  ⟨34266, .support (SupportBatch55.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok30 (by rfl) (by rfl))⟩,
  ⟨34269, .support (SupportBatch55.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok30 (by rfl) (by rfl))⟩,
  ⟨34271, .support (SupportBatch55.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok30 (by rfl) (by rfl))⟩,
  ⟨34275, .support (SupportBatch55.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok30 (by rfl) (by rfl))⟩,
  ⟨34276, .support (SupportBatch55.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok31 (by rfl) (by rfl))⟩,
  ⟨34287, .support (SupportBatch55.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok31 (by rfl) (by rfl))⟩,
  ⟨34288, .support (SupportBatch55.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok31 (by rfl) (by rfl))⟩,
  ⟨34289, .support (SupportBatch55.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok31 (by rfl) (by rfl))⟩,
  ⟨34294, .support (SupportBatch55.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok32 (by rfl) (by rfl))⟩,
  ⟨34301, .support (SupportBatch55.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok32 (by rfl) (by rfl))⟩,
  ⟨34318, .support (SupportBatch55.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok33 (by rfl) (by rfl))⟩,
  ⟨34322, .support (SupportBatch55.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok34 (by rfl) (by rfl))⟩,
  ⟨34352, .support (SupportBatch55.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok35 (by rfl) (by rfl))⟩,
  ⟨34353, .support (SupportBatch55.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok35 (by rfl) (by rfl))⟩,
  ⟨34357, .support (SupportBatch55.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok35 (by rfl) (by rfl))⟩,
  ⟨34359, .support (SupportBatch55.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok36 (by rfl) (by rfl))⟩,
  ⟨34361, .support (SupportBatch55.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok36 (by rfl) (by rfl))⟩,
  ⟨34369, .support (SupportBatch55.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok36 (by rfl) (by rfl))⟩,
  ⟨34385, .support (SupportBatch55.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok36 (by rfl) (by rfl))⟩,
  ⟨34436, .support (SupportBatch55.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok37 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block196.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block196.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes196
