module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block62
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch7

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes62
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨4785, .support (SupportBatch7.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok2 (by rfl) (by rfl))⟩,
  ⟨4786, .support (SupportBatch7.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok2 (by rfl) (by rfl))⟩,
  ⟨4801, .support (SupportBatch7.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok3 (by rfl) (by rfl))⟩,
  ⟨4805, .support (SupportBatch7.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok3 (by rfl) (by rfl))⟩,
  ⟨4809, .support (SupportBatch7.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok3 (by rfl) (by rfl))⟩,
  ⟨4838, .support (SupportBatch7.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok3 (by rfl) (by rfl))⟩,
  ⟨4843, .support (SupportBatch7.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok4 (by rfl) (by rfl))⟩,
  ⟨4862, .support (SupportBatch7.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok4 (by rfl) (by rfl))⟩,
  ⟨4891, .support (SupportBatch7.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok4 (by rfl) (by rfl))⟩,
  ⟨4944, .support (SupportBatch7.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok4 (by rfl) (by rfl))⟩,
  ⟨4946, .support (SupportBatch7.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok5 (by rfl) (by rfl))⟩,
  ⟨4959, .support (SupportBatch7.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok5 (by rfl) (by rfl))⟩,
  ⟨4960, .support (SupportBatch7.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok5 (by rfl) (by rfl))⟩,
  ⟨5027, .support (SupportBatch7.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok6 (by rfl) (by rfl))⟩,
  ⟨5072, .support (SupportBatch7.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok6 (by rfl) (by rfl))⟩,
  ⟨5096, .support (SupportBatch7.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok6 (by rfl) (by rfl))⟩,
  ⟨5097, .support (SupportBatch7.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok7 (by rfl) (by rfl))⟩,
  ⟨5106, .support (SupportBatch7.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok7 (by rfl) (by rfl))⟩,
  ⟨5113, .support (SupportBatch7.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok7 (by rfl) (by rfl))⟩,
  ⟨5116, .support (SupportBatch7.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok7 (by rfl) (by rfl))⟩,
  ⟨5123, .support (SupportBatch7.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok8 (by rfl) (by rfl))⟩,
  ⟨5127, .support (SupportBatch7.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok8 (by rfl) (by rfl))⟩,
  ⟨5134, .support (SupportBatch7.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok8 (by rfl) (by rfl))⟩,
  ⟨5152, .support (SupportBatch7.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok8 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block62.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block62.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes62
