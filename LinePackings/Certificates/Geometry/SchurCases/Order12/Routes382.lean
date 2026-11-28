module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block382
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch75

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes382
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨21325, .support (SupportBatch75.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok9 (by rfl) (by rfl))⟩,
  ⟨21334, .support (SupportBatch75.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok9 (by rfl) (by rfl))⟩,
  ⟨21340, .support (SupportBatch75.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok10 (by rfl) (by rfl))⟩,
  ⟨21343, .support (SupportBatch75.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok10 (by rfl) (by rfl))⟩,
  ⟨21345, .support (SupportBatch75.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok10 (by rfl) (by rfl))⟩,
  ⟨21354, .support (SupportBatch75.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok10 (by rfl) (by rfl))⟩,
  ⟨21359, .support (SupportBatch75.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok11 (by rfl) (by rfl))⟩,
  ⟨21360, .support (SupportBatch75.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok11 (by rfl) (by rfl))⟩,
  ⟨21362, .support (SupportBatch75.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok11 (by rfl) (by rfl))⟩,
  ⟨21365, .support (SupportBatch75.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok11 (by rfl) (by rfl))⟩,
  ⟨21376, .support (SupportBatch75.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok12 (by rfl) (by rfl))⟩,
  ⟨21387, .support (SupportBatch75.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok12 (by rfl) (by rfl))⟩,
  ⟨21389, .support (SupportBatch75.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok12 (by rfl) (by rfl))⟩,
  ⟨21390, .support (SupportBatch75.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok12 (by rfl) (by rfl))⟩,
  ⟨21392, .support (SupportBatch75.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok13 (by rfl) (by rfl))⟩,
  ⟨21393, .support (SupportBatch75.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok13 (by rfl) (by rfl))⟩,
  ⟨21395, .support (SupportBatch75.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok13 (by rfl) (by rfl))⟩,
  ⟨21399, .support (SupportBatch75.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok13 (by rfl) (by rfl))⟩,
  ⟨21401, .support (SupportBatch75.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok14 (by rfl) (by rfl))⟩,
  ⟨21402, .support (SupportBatch75.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok14 (by rfl) (by rfl))⟩,
  ⟨21403, .support (SupportBatch75.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok14 (by rfl) (by rfl))⟩,
  ⟨21404, .support (SupportBatch75.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok14 (by rfl) (by rfl))⟩,
  ⟨21405, .support (SupportBatch75.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok15 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block382.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block382.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes382
