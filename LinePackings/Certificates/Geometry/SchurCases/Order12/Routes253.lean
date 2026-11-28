module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block253
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch53

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes253
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨14744, .support (SupportBatch53.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok24 (by rfl) (by rfl))⟩,
  ⟨14745, .support (SupportBatch53.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok24 (by rfl) (by rfl))⟩,
  ⟨14747, .support (SupportBatch53.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok25 (by rfl) (by rfl))⟩,
  ⟨14749, .support (SupportBatch53.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok25 (by rfl) (by rfl))⟩,
  ⟨14750, .support (SupportBatch53.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok25 (by rfl) (by rfl))⟩,
  ⟨14751, .support (SupportBatch53.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok25 (by rfl) (by rfl))⟩,
  ⟨14757, .support (SupportBatch53.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok26 (by rfl) (by rfl))⟩,
  ⟨14758, .support (SupportBatch53.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok26 (by rfl) (by rfl))⟩,
  ⟨14759, .support (SupportBatch53.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok26 (by rfl) (by rfl))⟩,
  ⟨14761, .support (SupportBatch53.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok26 (by rfl) (by rfl))⟩,
  ⟨14762, .support (SupportBatch53.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok27 (by rfl) (by rfl))⟩,
  ⟨14763, .support (SupportBatch53.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok27 (by rfl) (by rfl))⟩,
  ⟨14764, .support (SupportBatch53.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok27 (by rfl) (by rfl))⟩,
  ⟨14765, .support (SupportBatch53.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok27 (by rfl) (by rfl))⟩,
  ⟨14766, .support (SupportBatch53.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok28 (by rfl) (by rfl))⟩,
  ⟨14767, .support (SupportBatch53.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok28 (by rfl) (by rfl))⟩,
  ⟨14768, .support (SupportBatch53.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok28 (by rfl) (by rfl))⟩,
  ⟨14769, .support (SupportBatch53.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok28 (by rfl) (by rfl))⟩,
  ⟨14770, .support (SupportBatch53.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok29 (by rfl) (by rfl))⟩,
  ⟨14771, .support (SupportBatch53.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok29 (by rfl) (by rfl))⟩,
  ⟨14773, .support (SupportBatch53.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok29 (by rfl) (by rfl))⟩,
  ⟨14774, .support (SupportBatch53.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok29 (by rfl) (by rfl))⟩,
  ⟨14775, .support (SupportBatch53.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok30 (by rfl) (by rfl))⟩,
  ⟨14776, .support (SupportBatch53.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok30 (by rfl) (by rfl))⟩,
  ⟨14777, .support (SupportBatch53.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok30 (by rfl) (by rfl))⟩,
  ⟨14779, .support (SupportBatch53.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok30 (by rfl) (by rfl))⟩,
  ⟨14780, .support (SupportBatch53.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok31 (by rfl) (by rfl))⟩,
  ⟨14781, .positive (stress1Chunk_sound StressBatch2.ok12 14781 (by decide))⟩,
  ⟨14782, .support (SupportBatch53.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok31 (by rfl) (by rfl))⟩,
  ⟨14783, .support (SupportBatch53.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok31 (by rfl) (by rfl))⟩,
  ⟨14784, .support (SupportBatch53.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok31 (by rfl) (by rfl))⟩,
  ⟨14785, .support (SupportBatch53.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok32 (by rfl) (by rfl))⟩,
  ⟨14786, .support (SupportBatch53.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok32 (by rfl) (by rfl))⟩,
  ⟨14788, .support (SupportBatch53.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok32 (by rfl) (by rfl))⟩,
  ⟨14790, .support (SupportBatch53.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok32 (by rfl) (by rfl))⟩,
  ⟨14791, .support (SupportBatch53.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok33 (by rfl) (by rfl))⟩,
  ⟨14795, .support (SupportBatch53.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok34 (by rfl) (by rfl))⟩,
  ⟨14796, .support (SupportBatch53.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok34 (by rfl) (by rfl))⟩,
  ⟨14797, .support (SupportBatch53.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok34 (by rfl) (by rfl))⟩,
  ⟨14810, .support (SupportBatch53.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok36 (by rfl) (by rfl))⟩,
  ⟨14811, .support (SupportBatch53.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok37 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block253.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block253.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes253
