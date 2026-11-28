module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block429
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch84

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes429
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨25398, .support (SupportBatch84.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok25 (by rfl) (by rfl))⟩,
  ⟨25404, .support (SupportBatch84.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok25 (by rfl) (by rfl))⟩,
  ⟨25407, .support (SupportBatch84.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok25 (by rfl) (by rfl))⟩,
  ⟨25409, .support (SupportBatch84.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok26 (by rfl) (by rfl))⟩,
  ⟨25410, .support (SupportBatch84.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok26 (by rfl) (by rfl))⟩,
  ⟨25414, .support (SupportBatch84.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok26 (by rfl) (by rfl))⟩,
  ⟨25426, .support (SupportBatch84.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok27 (by rfl) (by rfl))⟩,
  ⟨25442, .support (SupportBatch84.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok28 (by rfl) (by rfl))⟩,
  ⟨25444, .support (SupportBatch84.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok28 (by rfl) (by rfl))⟩,
  ⟨25450, .support (SupportBatch84.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok28 (by rfl) (by rfl))⟩,
  ⟨25456, .support (SupportBatch84.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok28 (by rfl) (by rfl))⟩,
  ⟨25460, .support (SupportBatch84.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok29 (by rfl) (by rfl))⟩,
  ⟨25462, .support (SupportBatch84.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok29 (by rfl) (by rfl))⟩,
  ⟨25466, .support (SupportBatch84.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok29 (by rfl) (by rfl))⟩,
  ⟨25469, .support (SupportBatch84.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok29 (by rfl) (by rfl))⟩,
  ⟨25472, .support (SupportBatch84.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok30 (by rfl) (by rfl))⟩,
  ⟨25473, .support (SupportBatch84.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok30 (by rfl) (by rfl))⟩,
  ⟨25474, .support (SupportBatch84.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok30 (by rfl) (by rfl))⟩,
  ⟨25475, .support (SupportBatch84.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok30 (by rfl) (by rfl))⟩,
  ⟨25476, .support (SupportBatch84.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok31 (by rfl) (by rfl))⟩,
  ⟨25477, .support (SupportBatch84.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok31 (by rfl) (by rfl))⟩,
  ⟨25480, .support (SupportBatch84.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok32 (by rfl) (by rfl))⟩,
  ⟨25481, .support (SupportBatch84.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok32 (by rfl) (by rfl))⟩,
  ⟨25482, .support (SupportBatch84.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok32 (by rfl) (by rfl))⟩,
  ⟨25484, .support (SupportBatch84.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok32 (by rfl) (by rfl))⟩,
  ⟨25485, .support (SupportBatch84.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok33 (by rfl) (by rfl))⟩,
  ⟨25486, .support (SupportBatch84.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok33 (by rfl) (by rfl))⟩,
  ⟨25487, .support (SupportBatch84.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok33 (by rfl) (by rfl))⟩,
  ⟨25488, .support (SupportBatch84.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok33 (by rfl) (by rfl))⟩,
  ⟨25490, .support (SupportBatch84.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok34 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block429.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block429.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes429
