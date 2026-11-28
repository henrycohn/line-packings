module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block371
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch73

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes371
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨20457, .support (SupportBatch73.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok22 (by rfl) (by rfl))⟩,
  ⟨20458, .support (SupportBatch73.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok23 (by rfl) (by rfl))⟩,
  ⟨20459, .support (SupportBatch73.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok23 (by rfl) (by rfl))⟩,
  ⟨20461, .support (SupportBatch73.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok23 (by rfl) (by rfl))⟩,
  ⟨20462, .support (SupportBatch73.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok23 (by rfl) (by rfl))⟩,
  ⟨20463, .support (SupportBatch73.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok24 (by rfl) (by rfl))⟩,
  ⟨20464, .support (SupportBatch73.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok24 (by rfl) (by rfl))⟩,
  ⟨20465, .support (SupportBatch73.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok24 (by rfl) (by rfl))⟩,
  ⟨20473, .support (SupportBatch73.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok24 (by rfl) (by rfl))⟩,
  ⟨20475, .support (SupportBatch73.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok25 (by rfl) (by rfl))⟩,
  ⟨20476, .support (SupportBatch73.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok25 (by rfl) (by rfl))⟩,
  ⟨20477, .support (SupportBatch73.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok25 (by rfl) (by rfl))⟩,
  ⟨20482, .support (SupportBatch73.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok25 (by rfl) (by rfl))⟩,
  ⟨20495, .support (SupportBatch73.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok26 (by rfl) (by rfl))⟩,
  ⟨20499, .support (SupportBatch73.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok26 (by rfl) (by rfl))⟩,
  ⟨20501, .support (SupportBatch73.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok26 (by rfl) (by rfl))⟩,
  ⟨20502, .support (SupportBatch73.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok27 (by rfl) (by rfl))⟩,
  ⟨20504, .support (SupportBatch73.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok27 (by rfl) (by rfl))⟩,
  ⟨20514, .support (SupportBatch73.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok27 (by rfl) (by rfl))⟩,
  ⟨20537, .support (SupportBatch73.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok28 (by rfl) (by rfl))⟩,
  ⟨20538, .support (SupportBatch73.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok28 (by rfl) (by rfl))⟩,
  ⟨20548, .support (SupportBatch73.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok29 (by rfl) (by rfl))⟩,
  ⟨20550, .support (SupportBatch73.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok29 (by rfl) (by rfl))⟩,
  ⟨20556, .support (SupportBatch73.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok29 (by rfl) (by rfl))⟩,
  ⟨20559, .support (SupportBatch73.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok29 (by rfl) (by rfl))⟩,
  ⟨20565, .support (SupportBatch73.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok30 (by rfl) (by rfl))⟩,
  ⟨20566, .support (SupportBatch73.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok30 (by rfl) (by rfl))⟩,
  ⟨20568, .support (SupportBatch73.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok30 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block371.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block371.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes371
