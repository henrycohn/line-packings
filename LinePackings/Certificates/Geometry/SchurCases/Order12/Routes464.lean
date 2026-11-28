module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block464
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch92

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes464
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨29505, .support (SupportBatch92.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok9 (by rfl) (by rfl))⟩,
  ⟨29518, .support (SupportBatch92.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok10 (by rfl) (by rfl))⟩,
  ⟨29533, .support (SupportBatch92.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok11 (by rfl) (by rfl))⟩,
  ⟨29552, .support (SupportBatch92.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok11 (by rfl) (by rfl))⟩,
  ⟨29553, .support (SupportBatch92.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok11 (by rfl) (by rfl))⟩,
  ⟨29554, .support (SupportBatch92.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok12 (by rfl) (by rfl))⟩,
  ⟨29555, .support (SupportBatch92.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok12 (by rfl) (by rfl))⟩,
  ⟨29561, .support (SupportBatch92.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok12 (by rfl) (by rfl))⟩,
  ⟨29562, .support (SupportBatch92.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok12 (by rfl) (by rfl))⟩,
  ⟨29563, .support (SupportBatch92.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok13 (by rfl) (by rfl))⟩,
  ⟨29617, .support (SupportBatch92.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok13 (by rfl) (by rfl))⟩,
  ⟨29618, .support (SupportBatch92.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok13 (by rfl) (by rfl))⟩,
  ⟨29619, .support (SupportBatch92.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok13 (by rfl) (by rfl))⟩,
  ⟨29626, .support (SupportBatch92.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok14 (by rfl) (by rfl))⟩,
  ⟨29635, .support (SupportBatch92.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok14 (by rfl) (by rfl))⟩,
  ⟨29638, .support (SupportBatch92.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok14 (by rfl) (by rfl))⟩,
  ⟨29640, .support (SupportBatch92.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok15 (by rfl) (by rfl))⟩,
  ⟨29649, .support (SupportBatch92.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok15 (by rfl) (by rfl))⟩,
  ⟨29656, .support (SupportBatch92.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok15 (by rfl) (by rfl))⟩,
  ⟨29659, .support (SupportBatch92.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok15 (by rfl) (by rfl))⟩,
  ⟨29661, .support (SupportBatch92.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok16 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block464.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block464.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes464
