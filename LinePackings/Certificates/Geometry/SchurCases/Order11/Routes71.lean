module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block71
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch23

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes71
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨11374, .support (SupportBatch23.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok27 (by rfl) (by rfl))⟩,
  ⟨11377, .support (SupportBatch23.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok27 (by rfl) (by rfl))⟩,
  ⟨11378, .support (SupportBatch23.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok28 (by rfl) (by rfl))⟩,
  ⟨11379, .support (SupportBatch23.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok28 (by rfl) (by rfl))⟩,
  ⟨11382, .support (SupportBatch23.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok28 (by rfl) (by rfl))⟩,
  ⟨11383, .support (SupportBatch23.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok28 (by rfl) (by rfl))⟩,
  ⟨11384, .support (SupportBatch23.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok29 (by rfl) (by rfl))⟩,
  ⟨11385, .support (SupportBatch23.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok29 (by rfl) (by rfl))⟩,
  ⟨11387, .support (SupportBatch23.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok29 (by rfl) (by rfl))⟩,
  ⟨11394, .support (SupportBatch23.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok29 (by rfl) (by rfl))⟩,
  ⟨11395, .support (SupportBatch23.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok30 (by rfl) (by rfl))⟩,
  ⟨11396, .support (SupportBatch23.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok30 (by rfl) (by rfl))⟩,
  ⟨11397, .support (SupportBatch23.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok30 (by rfl) (by rfl))⟩,
  ⟨11399, .support (SupportBatch23.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok30 (by rfl) (by rfl))⟩,
  ⟨11400, .support (SupportBatch23.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok31 (by rfl) (by rfl))⟩,
  ⟨11403, .support (SupportBatch23.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok31 (by rfl) (by rfl))⟩,
  ⟨11406, .support (SupportBatch23.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok31 (by rfl) (by rfl))⟩,
  ⟨11409, .support (SupportBatch23.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok31 (by rfl) (by rfl))⟩,
  ⟨11410, .support (SupportBatch23.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok32 (by rfl) (by rfl))⟩,
  ⟨11412, .support (SupportBatch23.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok32 (by rfl) (by rfl))⟩,
  ⟨11414, .support (SupportBatch23.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok32 (by rfl) (by rfl))⟩,
  ⟨11415, .support (SupportBatch23.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok32 (by rfl) (by rfl))⟩,
  ⟨11416, .support (SupportBatch23.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok33 (by rfl) (by rfl))⟩,
  ⟨11417, .support (SupportBatch23.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok33 (by rfl) (by rfl))⟩,
  ⟨11418, .support (SupportBatch23.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok33 (by rfl) (by rfl))⟩,
  ⟨11419, .support (SupportBatch23.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok33 (by rfl) (by rfl))⟩,
  ⟨11420, .support (SupportBatch23.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok34 (by rfl) (by rfl))⟩,
  ⟨11421, .support (SupportBatch23.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok34 (by rfl) (by rfl))⟩,
  ⟨11422, .support (SupportBatch23.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok34 (by rfl) (by rfl))⟩,
  ⟨11423, .support (SupportBatch23.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok34 (by rfl) (by rfl))⟩,
  ⟨11424, .support (SupportBatch23.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok35 (by rfl) (by rfl))⟩,
  ⟨11425, .support (SupportBatch23.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok35 (by rfl) (by rfl))⟩,
  ⟨11426, .support (SupportBatch23.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok35 (by rfl) (by rfl))⟩,
  ⟨11427, .support (SupportBatch23.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok35 (by rfl) (by rfl))⟩,
  ⟨11428, .support (SupportBatch23.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok36 (by rfl) (by rfl))⟩,
  ⟨11431, .support (SupportBatch23.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok36 (by rfl) (by rfl))⟩,
  ⟨11432, .support (SupportBatch23.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok36 (by rfl) (by rfl))⟩,
  ⟨11434, .support (SupportBatch23.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok36 (by rfl) (by rfl))⟩,
  ⟨11436, .support (SupportBatch23.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok37 (by rfl) (by rfl))⟩,
  ⟨11437, .support (SupportBatch23.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok37 (by rfl) (by rfl))⟩,
  ⟨11438, .support (SupportBatch23.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok37 (by rfl) (by rfl))⟩,
  ⟨11440, .support (SupportBatch23.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok37 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block71.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block71.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes71
