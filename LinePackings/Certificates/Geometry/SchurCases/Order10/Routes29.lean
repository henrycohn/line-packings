module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block29
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch3

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes29
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨2549, .support (SupportBatch3.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok23 (by rfl) (by rfl))⟩,
  ⟨2550, .support (SupportBatch3.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok23 (by rfl) (by rfl))⟩,
  ⟨2552, .support (SupportBatch3.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok24 (by rfl) (by rfl))⟩,
  ⟨2554, .support (SupportBatch3.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok24 (by rfl) (by rfl))⟩,
  ⟨2558, .support (SupportBatch3.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok25 (by rfl) (by rfl))⟩,
  ⟨2559, .support (SupportBatch3.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok25 (by rfl) (by rfl))⟩,
  ⟨2560, .support (SupportBatch3.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok25 (by rfl) (by rfl))⟩,
  ⟨2561, .support (SupportBatch3.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok25 (by rfl) (by rfl))⟩,
  ⟨2566, .support (SupportBatch3.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok26 (by rfl) (by rfl))⟩,
  ⟨2569, .support (SupportBatch3.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok26 (by rfl) (by rfl))⟩,
  ⟨2573, .support (SupportBatch3.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok26 (by rfl) (by rfl))⟩,
  ⟨2581, .support (SupportBatch3.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok27 (by rfl) (by rfl))⟩,
  ⟨2582, .support (SupportBatch3.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok27 (by rfl) (by rfl))⟩,
  ⟨2583, .support (SupportBatch3.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok27 (by rfl) (by rfl))⟩,
  ⟨2584, .support (SupportBatch3.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok28 (by rfl) (by rfl))⟩,
  ⟨2586, .support (SupportBatch3.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok28 (by rfl) (by rfl))⟩,
  ⟨2588, .support (SupportBatch3.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok28 (by rfl) (by rfl))⟩,
  ⟨2589, .support (SupportBatch3.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok28 (by rfl) (by rfl))⟩,
  ⟨2592, .support (SupportBatch3.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok29 (by rfl) (by rfl))⟩,
  ⟨2593, .support (SupportBatch3.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok29 (by rfl) (by rfl))⟩,
  ⟨2595, .support (SupportBatch3.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok29 (by rfl) (by rfl))⟩,
  ⟨2596, .support (SupportBatch3.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block29.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block29.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes29
