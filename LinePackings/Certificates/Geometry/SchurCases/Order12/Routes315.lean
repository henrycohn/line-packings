module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block315
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch64

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes315
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18345, .support (SupportBatch64.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok22 (by rfl) (by rfl))⟩,
  ⟨18346, .support (SupportBatch64.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok22 (by rfl) (by rfl))⟩,
  ⟨18347, .support (SupportBatch64.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok23 (by rfl) (by rfl))⟩,
  ⟨18350, .support (SupportBatch64.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok23 (by rfl) (by rfl))⟩,
  ⟨18351, .support (SupportBatch64.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok23 (by rfl) (by rfl))⟩,
  ⟨18352, .support (SupportBatch64.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok23 (by rfl) (by rfl))⟩,
  ⟨18353, .support (SupportBatch64.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok24 (by rfl) (by rfl))⟩,
  ⟨18354, .support (SupportBatch64.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok24 (by rfl) (by rfl))⟩,
  ⟨18355, .support (SupportBatch64.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok24 (by rfl) (by rfl))⟩,
  ⟨18356, .support (SupportBatch64.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok24 (by rfl) (by rfl))⟩,
  ⟨18357, .support (SupportBatch64.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok25 (by rfl) (by rfl))⟩,
  ⟨18358, .support (SupportBatch64.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok25 (by rfl) (by rfl))⟩,
  ⟨18359, .support (SupportBatch64.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok25 (by rfl) (by rfl))⟩,
  ⟨18360, .support (SupportBatch64.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok25 (by rfl) (by rfl))⟩,
  ⟨18361, .support (SupportBatch64.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok26 (by rfl) (by rfl))⟩,
  ⟨18362, .support (SupportBatch64.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok26 (by rfl) (by rfl))⟩,
  ⟨18363, .support (SupportBatch64.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok26 (by rfl) (by rfl))⟩,
  ⟨18365, .support (SupportBatch64.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok26 (by rfl) (by rfl))⟩,
  ⟨18366, .support (SupportBatch64.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok27 (by rfl) (by rfl))⟩,
  ⟨18367, .support (SupportBatch64.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok27 (by rfl) (by rfl))⟩,
  ⟨18368, .support (SupportBatch64.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok27 (by rfl) (by rfl))⟩,
  ⟨18369, .support (SupportBatch64.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok27 (by rfl) (by rfl))⟩,
  ⟨18370, .support (SupportBatch64.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok28 (by rfl) (by rfl))⟩,
  ⟨18371, .support (SupportBatch64.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok28 (by rfl) (by rfl))⟩,
  ⟨18372, .support (SupportBatch64.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok28 (by rfl) (by rfl))⟩,
  ⟨18373, .support (SupportBatch64.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok28 (by rfl) (by rfl))⟩,
  ⟨18374, .support (SupportBatch64.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok29 (by rfl) (by rfl))⟩,
  ⟨18375, .support (SupportBatch64.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok29 (by rfl) (by rfl))⟩,
  ⟨18376, .support (SupportBatch64.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok29 (by rfl) (by rfl))⟩,
  ⟨18377, .support (SupportBatch64.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok29 (by rfl) (by rfl))⟩,
  ⟨18378, .support (SupportBatch64.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok30 (by rfl) (by rfl))⟩,
  ⟨18379, .support (SupportBatch64.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok30 (by rfl) (by rfl))⟩,
  ⟨18380, .support (SupportBatch64.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok30 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block315.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block315.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes315
