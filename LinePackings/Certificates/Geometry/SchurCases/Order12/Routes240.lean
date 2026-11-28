module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block240
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch50

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes240
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨13628, .support (SupportBatch50.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok24 (by rfl) (by rfl))⟩,
  ⟨13629, .support (SupportBatch50.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok24 (by rfl) (by rfl))⟩,
  ⟨13631, .support (SupportBatch50.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok24 (by rfl) (by rfl))⟩,
  ⟨13633, .support (SupportBatch50.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok25 (by rfl) (by rfl))⟩,
  ⟨13635, .support (SupportBatch50.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok25 (by rfl) (by rfl))⟩,
  ⟨13637, .support (SupportBatch50.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok25 (by rfl) (by rfl))⟩,
  ⟨13638, .support (SupportBatch50.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok25 (by rfl) (by rfl))⟩,
  ⟨13639, .support (SupportBatch50.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok26 (by rfl) (by rfl))⟩,
  ⟨13640, .support (SupportBatch50.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok26 (by rfl) (by rfl))⟩,
  ⟨13642, .support (SupportBatch50.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok26 (by rfl) (by rfl))⟩,
  ⟨13644, .support (SupportBatch50.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok26 (by rfl) (by rfl))⟩,
  ⟨13645, .support (SupportBatch50.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok27 (by rfl) (by rfl))⟩,
  ⟨13646, .support (SupportBatch50.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok27 (by rfl) (by rfl))⟩,
  ⟨13648, .support (SupportBatch50.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok27 (by rfl) (by rfl))⟩,
  ⟨13649, .support (SupportBatch50.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok27 (by rfl) (by rfl))⟩,
  ⟨13650, .support (SupportBatch50.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok28 (by rfl) (by rfl))⟩,
  ⟨13651, .support (SupportBatch50.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok28 (by rfl) (by rfl))⟩,
  ⟨13652, .support (SupportBatch50.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok28 (by rfl) (by rfl))⟩,
  ⟨13659, .support (SupportBatch50.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok29 (by rfl) (by rfl))⟩,
  ⟨13662, .support (SupportBatch50.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok29 (by rfl) (by rfl))⟩,
  ⟨13664, .support (SupportBatch50.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok29 (by rfl) (by rfl))⟩,
  ⟨13669, .support (SupportBatch50.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok30 (by rfl) (by rfl))⟩,
  ⟨13670, .support (SupportBatch50.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok30 (by rfl) (by rfl))⟩,
  ⟨13672, .support (SupportBatch50.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok30 (by rfl) (by rfl))⟩,
  ⟨13673, .support (SupportBatch50.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok31 (by rfl) (by rfl))⟩,
  ⟨13675, .support (SupportBatch50.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok31 (by rfl) (by rfl))⟩,
  ⟨13682, .support (SupportBatch50.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok32 (by rfl) (by rfl))⟩,
  ⟨13684, .support (SupportBatch50.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok33 (by rfl) (by rfl))⟩,
  ⟨13685, .support (SupportBatch50.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok33 (by rfl) (by rfl))⟩,
  ⟨13686, .support (SupportBatch50.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok33 (by rfl) (by rfl))⟩,
  ⟨13690, .support (SupportBatch50.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok34 (by rfl) (by rfl))⟩,
  ⟨13691, .support (SupportBatch50.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok34 (by rfl) (by rfl))⟩,
  ⟨13692, .support (SupportBatch50.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok34 (by rfl) (by rfl))⟩,
  ⟨13698, .support (SupportBatch50.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok35 (by rfl) (by rfl))⟩,
  ⟨13699, .support (SupportBatch50.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok35 (by rfl) (by rfl))⟩,
  ⟨13700, .support (SupportBatch50.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok35 (by rfl) (by rfl))⟩,
  ⟨13702, .support (SupportBatch50.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok35 (by rfl) (by rfl))⟩,
  ⟨13704, .support (SupportBatch50.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok36 (by rfl) (by rfl))⟩,
  ⟨13706, .support (SupportBatch50.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok36 (by rfl) (by rfl))⟩,
  ⟨13708, .support (SupportBatch50.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok36 (by rfl) (by rfl))⟩,
  ⟨13709, .support (SupportBatch50.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok36 (by rfl) (by rfl))⟩,
  ⟨13710, .support (SupportBatch50.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok37 (by rfl) (by rfl))⟩,
  ⟨13712, .support (SupportBatch50.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok37 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block240.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block240.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes240
