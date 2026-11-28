module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block404
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch79

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes404
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨22555, .support (SupportBatch79.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch79.ok8 (by rfl) (by rfl))⟩,
  ⟨22557, .support (SupportBatch79.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch79.ok8 (by rfl) (by rfl))⟩,
  ⟨22558, .support (SupportBatch79.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch79.ok8 (by rfl) (by rfl))⟩,
  ⟨22559, .support (SupportBatch79.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch79.ok8 (by rfl) (by rfl))⟩,
  ⟨22560, .support (SupportBatch79.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch79.ok9 (by rfl) (by rfl))⟩,
  ⟨22565, .support (SupportBatch79.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch79.ok9 (by rfl) (by rfl))⟩,
  ⟨22568, .support (SupportBatch79.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch79.ok9 (by rfl) (by rfl))⟩,
  ⟨22569, .support (SupportBatch79.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch79.ok10 (by rfl) (by rfl))⟩,
  ⟨22570, .support (SupportBatch79.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch79.ok10 (by rfl) (by rfl))⟩,
  ⟨22571, .support (SupportBatch79.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch79.ok10 (by rfl) (by rfl))⟩,
  ⟨22572, .support (SupportBatch79.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch79.ok10 (by rfl) (by rfl))⟩,
  ⟨22580, .support (SupportBatch79.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch79.ok11 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block404.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block404.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes404
