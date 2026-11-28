module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block387
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch76

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes387
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨21644, .support (SupportBatch76.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok6 (by rfl) (by rfl))⟩,
  ⟨21646, .support (SupportBatch76.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok6 (by rfl) (by rfl))⟩,
  ⟨21668, .support (SupportBatch76.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok6 (by rfl) (by rfl))⟩,
  ⟨21689, .support (SupportBatch76.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok7 (by rfl) (by rfl))⟩,
  ⟨21691, .support (SupportBatch76.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok7 (by rfl) (by rfl))⟩,
  ⟨21692, .support (SupportBatch76.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok7 (by rfl) (by rfl))⟩,
  ⟨21693, .support (SupportBatch76.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok7 (by rfl) (by rfl))⟩,
  ⟨21694, .support (SupportBatch76.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok8 (by rfl) (by rfl))⟩,
  ⟨21695, .support (SupportBatch76.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok8 (by rfl) (by rfl))⟩,
  ⟨21696, .support (SupportBatch76.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok8 (by rfl) (by rfl))⟩,
  ⟨21698, .support (SupportBatch76.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok8 (by rfl) (by rfl))⟩,
  ⟨21701, .support (SupportBatch76.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok9 (by rfl) (by rfl))⟩,
  ⟨21702, .support (SupportBatch76.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok9 (by rfl) (by rfl))⟩,
  ⟨21703, .support (SupportBatch76.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok9 (by rfl) (by rfl))⟩,
  ⟨21705, .support (SupportBatch76.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok10 (by rfl) (by rfl))⟩,
  ⟨21706, .support (SupportBatch76.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok10 (by rfl) (by rfl))⟩,
  ⟨21707, .support (SupportBatch76.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok10 (by rfl) (by rfl))⟩,
  ⟨21708, .support (SupportBatch76.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block387.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block387.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes387
