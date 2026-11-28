module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block25
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes25
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨4310, .support (SupportBatch9.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok17 (by rfl) (by rfl))⟩,
  ⟨4311, .support (SupportBatch9.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok17 (by rfl) (by rfl))⟩,
  ⟨4312, .support (SupportBatch9.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok17 (by rfl) (by rfl))⟩,
  ⟨4313, .support (SupportBatch9.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok18 (by rfl) (by rfl))⟩,
  ⟨4314, .support (SupportBatch9.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok18 (by rfl) (by rfl))⟩,
  ⟨4315, .support (SupportBatch9.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok18 (by rfl) (by rfl))⟩,
  ⟨4316, .support (SupportBatch9.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok18 (by rfl) (by rfl))⟩,
  ⟨4317, .support (SupportBatch9.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok19 (by rfl) (by rfl))⟩,
  ⟨4318, .support (SupportBatch9.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok19 (by rfl) (by rfl))⟩,
  ⟨4320, .support (SupportBatch9.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok19 (by rfl) (by rfl))⟩,
  ⟨4321, .support (SupportBatch9.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok19 (by rfl) (by rfl))⟩,
  ⟨4322, .support (SupportBatch9.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok20 (by rfl) (by rfl))⟩,
  ⟨4324, .support (SupportBatch9.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok20 (by rfl) (by rfl))⟩,
  ⟨4325, .support (SupportBatch9.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok20 (by rfl) (by rfl))⟩,
  ⟨4326, .support (SupportBatch9.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok21 (by rfl) (by rfl))⟩,
  ⟨4327, .support (SupportBatch9.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok21 (by rfl) (by rfl))⟩,
  ⟨4328, .support (SupportBatch9.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok21 (by rfl) (by rfl))⟩,
  ⟨4329, .support (SupportBatch9.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok21 (by rfl) (by rfl))⟩,
  ⟨4330, .support (SupportBatch9.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok22 (by rfl) (by rfl))⟩,
  ⟨4331, .support (SupportBatch9.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok22 (by rfl) (by rfl))⟩,
  ⟨4332, .support (SupportBatch9.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok22 (by rfl) (by rfl))⟩,
  ⟨4333, .support (SupportBatch9.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok22 (by rfl) (by rfl))⟩,
  ⟨4334, .support (SupportBatch9.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok23 (by rfl) (by rfl))⟩,
  ⟨4335, .support (SupportBatch9.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok23 (by rfl) (by rfl))⟩,
  ⟨4336, .support (SupportBatch9.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok23 (by rfl) (by rfl))⟩,
  ⟨4337, .support (SupportBatch9.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok23 (by rfl) (by rfl))⟩,
  ⟨4338, .support (SupportBatch9.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok24 (by rfl) (by rfl))⟩,
  ⟨4339, .support (SupportBatch9.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok24 (by rfl) (by rfl))⟩,
  ⟨4340, .support (SupportBatch9.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok24 (by rfl) (by rfl))⟩,
  ⟨4341, .support (SupportBatch9.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok24 (by rfl) (by rfl))⟩,
  ⟨4342, .support (SupportBatch9.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok25 (by rfl) (by rfl))⟩,
  ⟨4343, .support (SupportBatch9.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok25 (by rfl) (by rfl))⟩,
  ⟨4344, .support (SupportBatch9.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok25 (by rfl) (by rfl))⟩,
  ⟨4345, .support (SupportBatch9.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok25 (by rfl) (by rfl))⟩,
  ⟨4346, .support (SupportBatch9.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok26 (by rfl) (by rfl))⟩,
  ⟨4347, .support (SupportBatch9.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok26 (by rfl) (by rfl))⟩,
  ⟨4348, .support (SupportBatch9.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok26 (by rfl) (by rfl))⟩,
  ⟨4349, .support (SupportBatch9.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok26 (by rfl) (by rfl))⟩,
  ⟨4350, .support (SupportBatch9.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok27 (by rfl) (by rfl))⟩,
  ⟨4351, .support (SupportBatch9.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok27 (by rfl) (by rfl))⟩,
  ⟨4352, .support (SupportBatch9.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok27 (by rfl) (by rfl))⟩,
  ⟨4353, .support (SupportBatch9.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok27 (by rfl) (by rfl))⟩,
  ⟨4354, .support (SupportBatch9.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok28 (by rfl) (by rfl))⟩,
  ⟨4355, .support (SupportBatch9.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok28 (by rfl) (by rfl))⟩,
  ⟨4357, .support (SupportBatch9.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok28 (by rfl) (by rfl))⟩,
  ⟨4359, .support (SupportBatch9.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok28 (by rfl) (by rfl))⟩,
  ⟨4360, .support (SupportBatch9.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok29 (by rfl) (by rfl))⟩,
  ⟨4361, .support (SupportBatch9.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok29 (by rfl) (by rfl))⟩,
  ⟨4362, .support (SupportBatch9.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok29 (by rfl) (by rfl))⟩,
  ⟨4363, .support (SupportBatch9.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok29 (by rfl) (by rfl))⟩,
  ⟨4364, .support (SupportBatch9.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok30 (by rfl) (by rfl))⟩,
  ⟨4365, .support (SupportBatch9.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok30 (by rfl) (by rfl))⟩,
  ⟨4366, .support (SupportBatch9.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok30 (by rfl) (by rfl))⟩,
  ⟨4368, .support (SupportBatch9.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok30 (by rfl) (by rfl))⟩,
  ⟨4369, .support (SupportBatch9.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok31 (by rfl) (by rfl))⟩,
  ⟨4370, .support (SupportBatch9.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok31 (by rfl) (by rfl))⟩,
  ⟨4371, .support (SupportBatch9.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok31 (by rfl) (by rfl))⟩,
  ⟨4372, .support (SupportBatch9.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok31 (by rfl) (by rfl))⟩,
  ⟨4373, .support (SupportBatch9.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok32 (by rfl) (by rfl))⟩,
  ⟨4374, .support (SupportBatch9.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok32 (by rfl) (by rfl))⟩,
  ⟨4375, .support (SupportBatch9.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok32 (by rfl) (by rfl))⟩,
  ⟨4376, .support (SupportBatch9.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok32 (by rfl) (by rfl))⟩,
  ⟨4377, .support (SupportBatch9.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok33 (by rfl) (by rfl))⟩,
  ⟨4378, .support (SupportBatch9.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok33 (by rfl) (by rfl))⟩,
  ⟨4379, .support (SupportBatch9.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok33 (by rfl) (by rfl))⟩,
  ⟨4380, .support (SupportBatch9.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok33 (by rfl) (by rfl))⟩,
  ⟨4381, .support (SupportBatch9.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok34 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block25.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block25.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes25
