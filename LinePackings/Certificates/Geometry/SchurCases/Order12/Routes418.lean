module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block418
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch82

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes418
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨23606, .support (SupportBatch82.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok9 (by rfl) (by rfl))⟩,
  ⟨23646, .support (SupportBatch82.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok11 (by rfl) (by rfl))⟩,
  ⟨23647, .support (SupportBatch82.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok11 (by rfl) (by rfl))⟩,
  ⟨23648, .support (SupportBatch82.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok11 (by rfl) (by rfl))⟩,
  ⟨23651, .support (SupportBatch82.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok12 (by rfl) (by rfl))⟩,
  ⟨23652, .support (SupportBatch82.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok12 (by rfl) (by rfl))⟩,
  ⟨23670, .support (SupportBatch82.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok13 (by rfl) (by rfl))⟩,
  ⟨23671, .support (SupportBatch82.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok13 (by rfl) (by rfl))⟩,
  ⟨23675, .support (SupportBatch82.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok14 (by rfl) (by rfl))⟩,
  ⟨23677, .support (SupportBatch82.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok14 (by rfl) (by rfl))⟩,
  ⟨23679, .support (SupportBatch82.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok14 (by rfl) (by rfl))⟩,
  ⟨23680, .support (SupportBatch82.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok14 (by rfl) (by rfl))⟩,
  ⟨23681, .support (SupportBatch82.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok15 (by rfl) (by rfl))⟩,
  ⟨23684, .support (SupportBatch82.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok15 (by rfl) (by rfl))⟩,
  ⟨23685, .support (SupportBatch82.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok15 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block418.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block418.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes418
