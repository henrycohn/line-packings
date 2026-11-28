module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block323
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch65

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes323
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18548, .support (SupportBatch65.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok23 (by rfl) (by rfl))⟩,
  ⟨18551, .support (SupportBatch65.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok24 (by rfl) (by rfl))⟩,
  ⟨18552, .support (SupportBatch65.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok24 (by rfl) (by rfl))⟩,
  ⟨18553, .support (SupportBatch65.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok24 (by rfl) (by rfl))⟩,
  ⟨18554, .support (SupportBatch65.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok24 (by rfl) (by rfl))⟩,
  ⟨18556, .support (SupportBatch65.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok25 (by rfl) (by rfl))⟩,
  ⟨18558, .support (SupportBatch65.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok25 (by rfl) (by rfl))⟩,
  ⟨18559, .support (SupportBatch65.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok25 (by rfl) (by rfl))⟩,
  ⟨18560, .support (SupportBatch65.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok25 (by rfl) (by rfl))⟩,
  ⟨18561, .support (SupportBatch65.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok26 (by rfl) (by rfl))⟩,
  ⟨18562, .support (SupportBatch65.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok26 (by rfl) (by rfl))⟩,
  ⟨18563, .support (SupportBatch65.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok26 (by rfl) (by rfl))⟩,
  ⟨18564, .support (SupportBatch65.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok26 (by rfl) (by rfl))⟩,
  ⟨18566, .support (SupportBatch65.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok27 (by rfl) (by rfl))⟩,
  ⟨18567, .support (SupportBatch65.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok27 (by rfl) (by rfl))⟩,
  ⟨18569, .support (SupportBatch65.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok27 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block323.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block323.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes323
