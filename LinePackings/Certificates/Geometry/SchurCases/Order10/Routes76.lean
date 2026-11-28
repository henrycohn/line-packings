module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block76
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch8

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes76
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨7273, .support (SupportBatch8.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok22 (by rfl) (by rfl))⟩,
  ⟨7286, .support (SupportBatch8.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok23 (by rfl) (by rfl))⟩,
  ⟨7287, .support (SupportBatch8.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok23 (by rfl) (by rfl))⟩,
  ⟨7288, .support (SupportBatch8.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok23 (by rfl) (by rfl))⟩,
  ⟨7289, .support (SupportBatch8.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok23 (by rfl) (by rfl))⟩,
  ⟨7293, .support (SupportBatch8.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok24 (by rfl) (by rfl))⟩,
  ⟨7298, .support (SupportBatch8.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok24 (by rfl) (by rfl))⟩,
  ⟨7305, .support (SupportBatch8.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok24 (by rfl) (by rfl))⟩,
  ⟨7307, .support (SupportBatch8.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok25 (by rfl) (by rfl))⟩,
  ⟨7311, .support (SupportBatch8.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok25 (by rfl) (by rfl))⟩,
  ⟨7312, .support (SupportBatch8.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok26 (by rfl) (by rfl))⟩,
  ⟨7316, .support (SupportBatch8.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok26 (by rfl) (by rfl))⟩,
  ⟨7322, .support (SupportBatch8.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok27 (by rfl) (by rfl))⟩,
  ⟨7324, .support (SupportBatch8.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok27 (by rfl) (by rfl))⟩,
  ⟨7325, .support (SupportBatch8.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok27 (by rfl) (by rfl))⟩,
  ⟨7326, .support (SupportBatch8.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok27 (by rfl) (by rfl))⟩,
  ⟨7327, .support (SupportBatch8.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok28 (by rfl) (by rfl))⟩,
  ⟨7328, .support (SupportBatch8.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok28 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block76.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block76.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes76
