module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block355
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch71

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes355
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19752, .support (SupportBatch71.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok11 (by rfl) (by rfl))⟩,
  ⟨19753, .support (SupportBatch71.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok12 (by rfl) (by rfl))⟩,
  ⟨19754, .support (SupportBatch71.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok12 (by rfl) (by rfl))⟩,
  ⟨19755, .support (SupportBatch71.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok12 (by rfl) (by rfl))⟩,
  ⟨19757, .support (SupportBatch71.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok12 (by rfl) (by rfl))⟩,
  ⟨19764, .support (SupportBatch71.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok13 (by rfl) (by rfl))⟩,
  ⟨19765, .support (SupportBatch71.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok13 (by rfl) (by rfl))⟩,
  ⟨19767, .support (SupportBatch71.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok13 (by rfl) (by rfl))⟩,
  ⟨19768, .support (SupportBatch71.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok13 (by rfl) (by rfl))⟩,
  ⟨19769, .support (SupportBatch71.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok14 (by rfl) (by rfl))⟩,
  ⟨19771, .support (SupportBatch71.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok14 (by rfl) (by rfl))⟩,
  ⟨19772, .support (SupportBatch71.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok14 (by rfl) (by rfl))⟩,
  ⟨19773, .support (SupportBatch71.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok14 (by rfl) (by rfl))⟩,
  ⟨19775, .support (SupportBatch71.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok15 (by rfl) (by rfl))⟩,
  ⟨19776, .support (SupportBatch71.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok15 (by rfl) (by rfl))⟩,
  ⟨19777, .support (SupportBatch71.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok15 (by rfl) (by rfl))⟩,
  ⟨19778, .support (SupportBatch71.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok15 (by rfl) (by rfl))⟩,
  ⟨19779, .support (SupportBatch71.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok16 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block355.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block355.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes355
