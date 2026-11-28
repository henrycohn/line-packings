module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block399
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch78

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes399
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨22262, .support (SupportBatch78.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok12 (by rfl) (by rfl))⟩,
  ⟨22263, .support (SupportBatch78.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok13 (by rfl) (by rfl))⟩,
  ⟨22264, .support (SupportBatch78.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok13 (by rfl) (by rfl))⟩,
  ⟨22265, .support (SupportBatch78.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok13 (by rfl) (by rfl))⟩,
  ⟨22266, .support (SupportBatch78.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok13 (by rfl) (by rfl))⟩,
  ⟨22268, .support (SupportBatch78.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok14 (by rfl) (by rfl))⟩,
  ⟨22270, .support (SupportBatch78.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok14 (by rfl) (by rfl))⟩,
  ⟨22275, .support (SupportBatch78.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok14 (by rfl) (by rfl))⟩,
  ⟨22278, .support (SupportBatch78.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok14 (by rfl) (by rfl))⟩,
  ⟨22283, .support (SupportBatch78.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok15 (by rfl) (by rfl))⟩,
  ⟨22284, .support (SupportBatch78.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok15 (by rfl) (by rfl))⟩,
  ⟨22286, .support (SupportBatch78.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok15 (by rfl) (by rfl))⟩,
  ⟨22287, .support (SupportBatch78.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok15 (by rfl) (by rfl))⟩,
  ⟨22289, .support (SupportBatch78.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok16 (by rfl) (by rfl))⟩,
  ⟨22290, .support (SupportBatch78.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok16 (by rfl) (by rfl))⟩,
  ⟨22291, .support (SupportBatch78.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok16 (by rfl) (by rfl))⟩,
  ⟨22292, .support (SupportBatch78.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok16 (by rfl) (by rfl))⟩,
  ⟨22293, .support (SupportBatch78.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok17 (by rfl) (by rfl))⟩,
  ⟨22294, .support (SupportBatch78.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok17 (by rfl) (by rfl))⟩,
  ⟨22295, .support (SupportBatch78.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok17 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block399.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block399.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes399
