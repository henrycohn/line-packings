module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block161
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch47

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes161
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨23614, .support (SupportBatch47.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok27 (by rfl) (by rfl))⟩,
  ⟨23615, .support (SupportBatch47.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok27 (by rfl) (by rfl))⟩,
  ⟨23616, .support (SupportBatch47.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok28 (by rfl) (by rfl))⟩,
  ⟨23617, .support (SupportBatch47.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok28 (by rfl) (by rfl))⟩,
  ⟨23619, .support (SupportBatch47.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok28 (by rfl) (by rfl))⟩,
  ⟨23620, .support (SupportBatch47.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok28 (by rfl) (by rfl))⟩,
  ⟨23624, .support (SupportBatch47.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok29 (by rfl) (by rfl))⟩,
  ⟨23625, .support (SupportBatch47.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok29 (by rfl) (by rfl))⟩,
  ⟨23627, .support (SupportBatch47.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok29 (by rfl) (by rfl))⟩,
  ⟨23628, .support (SupportBatch47.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok29 (by rfl) (by rfl))⟩,
  ⟨23630, .support (SupportBatch47.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok30 (by rfl) (by rfl))⟩,
  ⟨23632, .support (SupportBatch47.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok30 (by rfl) (by rfl))⟩,
  ⟨23636, .support (SupportBatch47.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok30 (by rfl) (by rfl))⟩,
  ⟨23642, .support (SupportBatch47.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok30 (by rfl) (by rfl))⟩,
  ⟨23644, .support (SupportBatch47.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok31 (by rfl) (by rfl))⟩,
  ⟨23662, .support (SupportBatch47.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok31 (by rfl) (by rfl))⟩,
  ⟨23663, .support (SupportBatch47.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok31 (by rfl) (by rfl))⟩,
  ⟨23664, .support (SupportBatch47.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok32 (by rfl) (by rfl))⟩,
  ⟨23665, .support (SupportBatch47.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok32 (by rfl) (by rfl))⟩,
  ⟨23666, .support (SupportBatch47.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok32 (by rfl) (by rfl))⟩,
  ⟨23667, .support (SupportBatch47.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok32 (by rfl) (by rfl))⟩,
  ⟨23668, .support (SupportBatch47.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok33 (by rfl) (by rfl))⟩,
  ⟨23669, .support (SupportBatch47.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok33 (by rfl) (by rfl))⟩,
  ⟨23670, .support (SupportBatch47.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok33 (by rfl) (by rfl))⟩,
  ⟨23671, .support (SupportBatch47.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok33 (by rfl) (by rfl))⟩,
  ⟨23672, .support (SupportBatch47.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok34 (by rfl) (by rfl))⟩,
  ⟨23673, .support (SupportBatch47.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok34 (by rfl) (by rfl))⟩,
  ⟨23674, .support (SupportBatch47.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok34 (by rfl) (by rfl))⟩,
  ⟨23675, .support (SupportBatch47.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok34 (by rfl) (by rfl))⟩,
  ⟨23677, .support (SupportBatch47.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok35 (by rfl) (by rfl))⟩,
  ⟨23682, .support (SupportBatch47.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok35 (by rfl) (by rfl))⟩,
  ⟨23684, .support (SupportBatch47.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block161.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block161.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes161
