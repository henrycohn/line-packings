module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block84
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch20

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes84
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5722, .support (SupportBatch20.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok25 (by rfl) (by rfl))⟩,
  ⟨5723, .support (SupportBatch20.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok26 (by rfl) (by rfl))⟩,
  ⟨5724, .support (SupportBatch20.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok26 (by rfl) (by rfl))⟩,
  ⟨5725, .support (SupportBatch20.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok26 (by rfl) (by rfl))⟩,
  ⟨5726, .support (SupportBatch20.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok26 (by rfl) (by rfl))⟩,
  ⟨5727, .support (SupportBatch20.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok27 (by rfl) (by rfl))⟩,
  ⟨5728, .support (SupportBatch20.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok27 (by rfl) (by rfl))⟩,
  ⟨5729, .support (SupportBatch20.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok27 (by rfl) (by rfl))⟩,
  ⟨5730, .support (SupportBatch20.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok27 (by rfl) (by rfl))⟩,
  ⟨5731, .support (SupportBatch20.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok28 (by rfl) (by rfl))⟩,
  ⟨5732, .support (SupportBatch20.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok28 (by rfl) (by rfl))⟩,
  ⟨5733, .support (SupportBatch20.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok28 (by rfl) (by rfl))⟩,
  ⟨5734, .support (SupportBatch20.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok28 (by rfl) (by rfl))⟩,
  ⟨5735, .support (SupportBatch20.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok29 (by rfl) (by rfl))⟩,
  ⟨5736, .support (SupportBatch20.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok29 (by rfl) (by rfl))⟩,
  ⟨5737, .support (SupportBatch20.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok29 (by rfl) (by rfl))⟩,
  ⟨5738, .support (SupportBatch20.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok29 (by rfl) (by rfl))⟩,
  ⟨5739, .support (SupportBatch20.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok30 (by rfl) (by rfl))⟩,
  ⟨5740, .support (SupportBatch20.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok30 (by rfl) (by rfl))⟩,
  ⟨5741, .support (SupportBatch20.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok30 (by rfl) (by rfl))⟩,
  ⟨5742, .support (SupportBatch20.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok30 (by rfl) (by rfl))⟩,
  ⟨5743, .support (SupportBatch20.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok31 (by rfl) (by rfl))⟩,
  ⟨5744, .support (SupportBatch20.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok31 (by rfl) (by rfl))⟩,
  ⟨5745, .support (SupportBatch20.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok31 (by rfl) (by rfl))⟩,
  ⟨5746, .support (SupportBatch20.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok31 (by rfl) (by rfl))⟩,
  ⟨5747, .support (SupportBatch20.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok32 (by rfl) (by rfl))⟩,
  ⟨5748, .support (SupportBatch20.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok32 (by rfl) (by rfl))⟩,
  ⟨5749, .support (SupportBatch20.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok32 (by rfl) (by rfl))⟩,
  ⟨5750, .support (SupportBatch20.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok32 (by rfl) (by rfl))⟩,
  ⟨5751, .support (SupportBatch20.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok33 (by rfl) (by rfl))⟩,
  ⟨5752, .support (SupportBatch20.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok33 (by rfl) (by rfl))⟩,
  ⟨5753, .support (SupportBatch20.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok33 (by rfl) (by rfl))⟩,
  ⟨5754, .support (SupportBatch20.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok33 (by rfl) (by rfl))⟩,
  ⟨5755, .support (SupportBatch20.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok34 (by rfl) (by rfl))⟩,
  ⟨5756, .support (SupportBatch20.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok34 (by rfl) (by rfl))⟩,
  ⟨5757, .support (SupportBatch20.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok34 (by rfl) (by rfl))⟩,
  ⟨5758, .support (SupportBatch20.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok34 (by rfl) (by rfl))⟩,
  ⟨5759, .support (SupportBatch20.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block84.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block84.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes84
