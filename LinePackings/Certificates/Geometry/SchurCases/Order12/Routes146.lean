module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block146
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch33

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes146
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9350, .support (SupportBatch33.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok23 (by rfl) (by rfl))⟩,
  ⟨9351, .support (SupportBatch33.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok23 (by rfl) (by rfl))⟩,
  ⟨9352, .support (SupportBatch33.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok23 (by rfl) (by rfl))⟩,
  ⟨9353, .support (SupportBatch33.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok24 (by rfl) (by rfl))⟩,
  ⟨9354, .support (SupportBatch33.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok24 (by rfl) (by rfl))⟩,
  ⟨9355, .support (SupportBatch33.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok24 (by rfl) (by rfl))⟩,
  ⟨9356, .support (SupportBatch33.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok24 (by rfl) (by rfl))⟩,
  ⟨9357, .support (SupportBatch33.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok25 (by rfl) (by rfl))⟩,
  ⟨9358, .support (SupportBatch33.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok25 (by rfl) (by rfl))⟩,
  ⟨9359, .support (SupportBatch33.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok25 (by rfl) (by rfl))⟩,
  ⟨9361, .support (SupportBatch33.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok25 (by rfl) (by rfl))⟩,
  ⟨9362, .support (SupportBatch33.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok26 (by rfl) (by rfl))⟩,
  ⟨9363, .support (SupportBatch33.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok26 (by rfl) (by rfl))⟩,
  ⟨9364, .support (SupportBatch33.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok26 (by rfl) (by rfl))⟩,
  ⟨9365, .support (SupportBatch33.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok26 (by rfl) (by rfl))⟩,
  ⟨9366, .support (SupportBatch33.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok27 (by rfl) (by rfl))⟩,
  ⟨9367, .support (SupportBatch33.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok27 (by rfl) (by rfl))⟩,
  ⟨9368, .support (SupportBatch33.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok27 (by rfl) (by rfl))⟩,
  ⟨9369, .support (SupportBatch33.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok27 (by rfl) (by rfl))⟩,
  ⟨9370, .support (SupportBatch33.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok28 (by rfl) (by rfl))⟩,
  ⟨9371, .support (SupportBatch33.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok28 (by rfl) (by rfl))⟩,
  ⟨9373, .support (SupportBatch33.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok28 (by rfl) (by rfl))⟩,
  ⟨9374, .support (SupportBatch33.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok28 (by rfl) (by rfl))⟩,
  ⟨9375, .support (SupportBatch33.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok29 (by rfl) (by rfl))⟩,
  ⟨9376, .support (SupportBatch33.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok29 (by rfl) (by rfl))⟩,
  ⟨9378, .support (SupportBatch33.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok29 (by rfl) (by rfl))⟩,
  ⟨9379, .support (SupportBatch33.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok29 (by rfl) (by rfl))⟩,
  ⟨9381, .support (SupportBatch33.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok30 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block146.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block146.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes146
