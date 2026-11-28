module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block63
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch7

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes63
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨5160, .support (SupportBatch7.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok9 (by rfl) (by rfl))⟩,
  ⟨5162, .support (SupportBatch7.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok9 (by rfl) (by rfl))⟩,
  ⟨5164, .support (SupportBatch7.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok9 (by rfl) (by rfl))⟩,
  ⟨5165, .support (SupportBatch7.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok9 (by rfl) (by rfl))⟩,
  ⟨5166, .support (SupportBatch7.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok10 (by rfl) (by rfl))⟩,
  ⟨5168, .support (SupportBatch7.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok10 (by rfl) (by rfl))⟩,
  ⟨5171, .support (SupportBatch7.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok10 (by rfl) (by rfl))⟩,
  ⟨5173, .support (SupportBatch7.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok10 (by rfl) (by rfl))⟩,
  ⟨5184, .support (SupportBatch7.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok11 (by rfl) (by rfl))⟩,
  ⟨5208, .support (SupportBatch7.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok11 (by rfl) (by rfl))⟩,
  ⟨5215, .support (SupportBatch7.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok11 (by rfl) (by rfl))⟩,
  ⟨5221, .support (SupportBatch7.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok11 (by rfl) (by rfl))⟩,
  ⟨5223, .support (SupportBatch7.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok12 (by rfl) (by rfl))⟩,
  ⟨5227, .support (SupportBatch7.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok12 (by rfl) (by rfl))⟩,
  ⟨5246, .support (SupportBatch7.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok13 (by rfl) (by rfl))⟩,
  ⟨5255, .support (SupportBatch7.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok14 (by rfl) (by rfl))⟩,
  ⟨5260, .support (SupportBatch7.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok14 (by rfl) (by rfl))⟩,
  ⟨5264, .support (SupportBatch7.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok14 (by rfl) (by rfl))⟩,
  ⟨5266, .support (SupportBatch7.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok14 (by rfl) (by rfl))⟩,
  ⟨5283, .support (SupportBatch7.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok15 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block63.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block63.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes63
