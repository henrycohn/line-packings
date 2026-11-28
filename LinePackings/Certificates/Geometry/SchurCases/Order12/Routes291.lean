module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block291
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch60

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes291
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨17306, .support (SupportBatch60.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok26 (by rfl) (by rfl))⟩,
  ⟨17311, .support (SupportBatch60.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok26 (by rfl) (by rfl))⟩,
  ⟨17314, .support (SupportBatch60.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok27 (by rfl) (by rfl))⟩,
  ⟨17317, .support (SupportBatch60.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok27 (by rfl) (by rfl))⟩,
  ⟨17319, .support (SupportBatch60.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok27 (by rfl) (by rfl))⟩,
  ⟨17321, .support (SupportBatch60.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok27 (by rfl) (by rfl))⟩,
  ⟨17325, .support (SupportBatch60.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok28 (by rfl) (by rfl))⟩,
  ⟨17327, .support (SupportBatch60.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok28 (by rfl) (by rfl))⟩,
  ⟨17330, .support (SupportBatch60.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok28 (by rfl) (by rfl))⟩,
  ⟨17336, .support (SupportBatch60.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok28 (by rfl) (by rfl))⟩,
  ⟨17339, .support (SupportBatch60.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok29 (by rfl) (by rfl))⟩,
  ⟨17342, .support (SupportBatch60.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok29 (by rfl) (by rfl))⟩,
  ⟨17346, .support (SupportBatch60.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok29 (by rfl) (by rfl))⟩,
  ⟨17347, .support (SupportBatch60.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok29 (by rfl) (by rfl))⟩,
  ⟨17349, .support (SupportBatch60.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok30 (by rfl) (by rfl))⟩,
  ⟨17351, .support (SupportBatch60.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok30 (by rfl) (by rfl))⟩,
  ⟨17352, .support (SupportBatch60.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok30 (by rfl) (by rfl))⟩,
  ⟨17357, .support (SupportBatch60.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok30 (by rfl) (by rfl))⟩,
  ⟨17369, .support (SupportBatch60.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok31 (by rfl) (by rfl))⟩,
  ⟨17387, .support (SupportBatch60.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok31 (by rfl) (by rfl))⟩,
  ⟨17395, .support (SupportBatch60.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok31 (by rfl) (by rfl))⟩,
  ⟨17396, .support (SupportBatch60.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok32 (by rfl) (by rfl))⟩,
  ⟨17397, .support (SupportBatch60.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok32 (by rfl) (by rfl))⟩,
  ⟨17402, .support (SupportBatch60.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok32 (by rfl) (by rfl))⟩,
  ⟨17404, .support (SupportBatch60.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok32 (by rfl) (by rfl))⟩,
  ⟨17405, .support (SupportBatch60.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok33 (by rfl) (by rfl))⟩,
  ⟨17407, .support (SupportBatch60.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok33 (by rfl) (by rfl))⟩,
  ⟨17408, .support (SupportBatch60.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok33 (by rfl) (by rfl))⟩,
  ⟨17410, .support (SupportBatch60.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok33 (by rfl) (by rfl))⟩,
  ⟨17411, .support (SupportBatch60.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok34 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block291.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block291.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes291
