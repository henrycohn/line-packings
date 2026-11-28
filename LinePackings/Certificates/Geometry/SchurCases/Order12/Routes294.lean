module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block294
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch61

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes294
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨17513, .support (SupportBatch61.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok11 (by rfl) (by rfl))⟩,
  ⟨17515, .support (SupportBatch61.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok12 (by rfl) (by rfl))⟩,
  ⟨17516, .support (SupportBatch61.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok12 (by rfl) (by rfl))⟩,
  ⟨17518, .support (SupportBatch61.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok12 (by rfl) (by rfl))⟩,
  ⟨17519, .support (SupportBatch61.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok12 (by rfl) (by rfl))⟩,
  ⟨17521, .support (SupportBatch61.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok13 (by rfl) (by rfl))⟩,
  ⟨17522, .support (SupportBatch61.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok13 (by rfl) (by rfl))⟩,
  ⟨17523, .support (SupportBatch61.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok13 (by rfl) (by rfl))⟩,
  ⟨17524, .support (SupportBatch61.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok13 (by rfl) (by rfl))⟩,
  ⟨17525, .support (SupportBatch61.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok14 (by rfl) (by rfl))⟩,
  ⟨17528, .support (SupportBatch61.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok14 (by rfl) (by rfl))⟩,
  ⟨17529, .support (SupportBatch61.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok14 (by rfl) (by rfl))⟩,
  ⟨17530, .support (SupportBatch61.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok14 (by rfl) (by rfl))⟩,
  ⟨17531, .support (SupportBatch61.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok15 (by rfl) (by rfl))⟩,
  ⟨17532, .support (SupportBatch61.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok15 (by rfl) (by rfl))⟩,
  ⟨17537, .support (SupportBatch61.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok15 (by rfl) (by rfl))⟩,
  ⟨17539, .support (SupportBatch61.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok15 (by rfl) (by rfl))⟩,
  ⟨17540, .support (SupportBatch61.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok16 (by rfl) (by rfl))⟩,
  ⟨17541, .support (SupportBatch61.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok16 (by rfl) (by rfl))⟩,
  ⟨17542, .support (SupportBatch61.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok16 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block294.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block294.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes294
