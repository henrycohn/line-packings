module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block112
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch35

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes112
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨16313, .support (SupportBatch35.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok21 (by rfl) (by rfl))⟩,
  ⟨16314, .support (SupportBatch35.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok21 (by rfl) (by rfl))⟩,
  ⟨16315, .support (SupportBatch35.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok21 (by rfl) (by rfl))⟩,
  ⟨16317, .support (SupportBatch35.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok22 (by rfl) (by rfl))⟩,
  ⟨16318, .support (SupportBatch35.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok22 (by rfl) (by rfl))⟩,
  ⟨16324, .support (SupportBatch35.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok22 (by rfl) (by rfl))⟩,
  ⟨16326, .support (SupportBatch35.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok23 (by rfl) (by rfl))⟩,
  ⟨16328, .support (SupportBatch35.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok23 (by rfl) (by rfl))⟩,
  ⟨16330, .support (SupportBatch35.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok23 (by rfl) (by rfl))⟩,
  ⟨16331, .support (SupportBatch35.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok24 (by rfl) (by rfl))⟩,
  ⟨16333, .support (SupportBatch35.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok24 (by rfl) (by rfl))⟩,
  ⟨16335, .support (SupportBatch35.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok24 (by rfl) (by rfl))⟩,
  ⟨16336, .support (SupportBatch35.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok24 (by rfl) (by rfl))⟩,
  ⟨16338, .support (SupportBatch35.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok25 (by rfl) (by rfl))⟩,
  ⟨16339, .support (SupportBatch35.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok25 (by rfl) (by rfl))⟩,
  ⟨16340, .support (SupportBatch35.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok25 (by rfl) (by rfl))⟩,
  ⟨16342, .support (SupportBatch35.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok25 (by rfl) (by rfl))⟩,
  ⟨16343, .support (SupportBatch35.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok26 (by rfl) (by rfl))⟩,
  ⟨16346, .support (SupportBatch35.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok26 (by rfl) (by rfl))⟩,
  ⟨16347, .support (SupportBatch35.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok26 (by rfl) (by rfl))⟩,
  ⟨16348, .support (SupportBatch35.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok26 (by rfl) (by rfl))⟩,
  ⟨16349, .support (SupportBatch35.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok27 (by rfl) (by rfl))⟩,
  ⟨16350, .support (SupportBatch35.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok27 (by rfl) (by rfl))⟩,
  ⟨16351, .support (SupportBatch35.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok27 (by rfl) (by rfl))⟩,
  ⟨16352, .support (SupportBatch35.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok27 (by rfl) (by rfl))⟩,
  ⟨16354, .support (SupportBatch35.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok28 (by rfl) (by rfl))⟩,
  ⟨16356, .support (SupportBatch35.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok28 (by rfl) (by rfl))⟩,
  ⟨16358, .support (SupportBatch35.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok28 (by rfl) (by rfl))⟩,
  ⟨16359, .support (SupportBatch35.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok28 (by rfl) (by rfl))⟩,
  ⟨16360, .support (SupportBatch35.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok29 (by rfl) (by rfl))⟩,
  ⟨16361, .support (SupportBatch35.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok29 (by rfl) (by rfl))⟩,
  ⟨16362, .support (SupportBatch35.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok29 (by rfl) (by rfl))⟩,
  ⟨16364, .support (SupportBatch35.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok30 (by rfl) (by rfl))⟩,
  ⟨16365, .support (SupportBatch35.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok30 (by rfl) (by rfl))⟩,
  ⟨16366, .support (SupportBatch35.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok30 (by rfl) (by rfl))⟩,
  ⟨16367, .support (SupportBatch35.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok30 (by rfl) (by rfl))⟩,
  ⟨16368, .support (SupportBatch35.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok31 (by rfl) (by rfl))⟩,
  ⟨16369, .support (SupportBatch35.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok31 (by rfl) (by rfl))⟩,
  ⟨16370, .support (SupportBatch35.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok31 (by rfl) (by rfl))⟩,
  ⟨16371, .support (SupportBatch35.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok31 (by rfl) (by rfl))⟩,
  ⟨16372, .support (SupportBatch35.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok32 (by rfl) (by rfl))⟩,
  ⟨16373, .support (SupportBatch35.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok32 (by rfl) (by rfl))⟩,
  ⟨16374, .support (SupportBatch35.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok32 (by rfl) (by rfl))⟩,
  ⟨16375, .support (SupportBatch35.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok32 (by rfl) (by rfl))⟩,
  ⟨16377, .support (SupportBatch35.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok33 (by rfl) (by rfl))⟩,
  ⟨16379, .support (SupportBatch35.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok33 (by rfl) (by rfl))⟩,
  ⟨16380, .support (SupportBatch35.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok33 (by rfl) (by rfl))⟩,
  ⟨16381, .support (SupportBatch35.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok33 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block112.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block112.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes112
