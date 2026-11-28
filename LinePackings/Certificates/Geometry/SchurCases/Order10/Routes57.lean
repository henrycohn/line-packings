module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block57
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch6

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes57
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨4336, .support (SupportBatch6.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok25 (by rfl) (by rfl))⟩,
  ⟨4337, .support (SupportBatch6.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok25 (by rfl) (by rfl))⟩,
  ⟨4339, .support (SupportBatch6.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok25 (by rfl) (by rfl))⟩,
  ⟨4341, .support (SupportBatch6.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok26 (by rfl) (by rfl))⟩,
  ⟨4345, .support (SupportBatch6.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok26 (by rfl) (by rfl))⟩,
  ⟨4351, .support (SupportBatch6.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok26 (by rfl) (by rfl))⟩,
  ⟨4352, .support (SupportBatch6.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok27 (by rfl) (by rfl))⟩,
  ⟨4355, .support (SupportBatch6.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok27 (by rfl) (by rfl))⟩,
  ⟨4356, .support (SupportBatch6.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok27 (by rfl) (by rfl))⟩,
  ⟨4357, .support (SupportBatch6.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok27 (by rfl) (by rfl))⟩,
  ⟨4358, .support (SupportBatch6.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok28 (by rfl) (by rfl))⟩,
  ⟨4360, .support (SupportBatch6.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok28 (by rfl) (by rfl))⟩,
  ⟨4371, .support (SupportBatch6.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok28 (by rfl) (by rfl))⟩,
  ⟨4373, .support (SupportBatch6.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok28 (by rfl) (by rfl))⟩,
  ⟨4374, .support (SupportBatch6.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok29 (by rfl) (by rfl))⟩,
  ⟨4375, .support (SupportBatch6.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok29 (by rfl) (by rfl))⟩,
  ⟨4376, .support (SupportBatch6.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok29 (by rfl) (by rfl))⟩,
  ⟨4378, .support (SupportBatch6.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block57.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block57.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes57
