module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block262
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch55

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes262
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15298, .support (SupportBatch55.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok9 (by rfl) (by rfl))⟩,
  ⟨15299, .support (SupportBatch55.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok10 (by rfl) (by rfl))⟩,
  ⟨15300, .support (SupportBatch55.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok10 (by rfl) (by rfl))⟩,
  ⟨15301, .support (SupportBatch55.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok10 (by rfl) (by rfl))⟩,
  ⟨15302, .support (SupportBatch55.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok10 (by rfl) (by rfl))⟩,
  ⟨15306, .support (SupportBatch55.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok11 (by rfl) (by rfl))⟩,
  ⟨15308, .support (SupportBatch55.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok12 (by rfl) (by rfl))⟩,
  ⟨15309, .support (SupportBatch55.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok12 (by rfl) (by rfl))⟩,
  ⟨15310, .support (SupportBatch55.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok12 (by rfl) (by rfl))⟩,
  ⟨15312, .support (SupportBatch55.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok12 (by rfl) (by rfl))⟩,
  ⟨15313, .support (SupportBatch55.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok13 (by rfl) (by rfl))⟩,
  ⟨15315, .support (SupportBatch55.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok13 (by rfl) (by rfl))⟩,
  ⟨15319, .support (SupportBatch55.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok13 (by rfl) (by rfl))⟩,
  ⟨15324, .support (SupportBatch55.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok14 (by rfl) (by rfl))⟩,
  ⟨15325, .support (SupportBatch55.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok14 (by rfl) (by rfl))⟩,
  ⟨15326, .support (SupportBatch55.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok14 (by rfl) (by rfl))⟩,
  ⟨15334, .support (SupportBatch55.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok15 (by rfl) (by rfl))⟩,
  ⟨15335, .support (SupportBatch55.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok15 (by rfl) (by rfl))⟩,
  ⟨15336, .support (SupportBatch55.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok15 (by rfl) (by rfl))⟩,
  ⟨15337, .support (SupportBatch55.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok15 (by rfl) (by rfl))⟩,
  ⟨15339, .support (SupportBatch55.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok16 (by rfl) (by rfl))⟩,
  ⟨15341, .support (SupportBatch55.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok16 (by rfl) (by rfl))⟩,
  ⟨15342, .support (SupportBatch55.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok16 (by rfl) (by rfl))⟩,
  ⟨15343, .support (SupportBatch55.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok16 (by rfl) (by rfl))⟩,
  ⟨15344, .support (SupportBatch55.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok17 (by rfl) (by rfl))⟩,
  ⟨15346, .support (SupportBatch55.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok17 (by rfl) (by rfl))⟩,
  ⟨15347, .support (SupportBatch55.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok17 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block262.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block262.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes262
