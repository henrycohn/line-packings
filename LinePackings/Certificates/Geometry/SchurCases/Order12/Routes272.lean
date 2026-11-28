module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block272
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch57

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes272
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15723, .support (SupportBatch57.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok3 (by rfl) (by rfl))⟩,
  ⟨15737, .support (SupportBatch57.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok6 (by rfl) (by rfl))⟩,
  ⟨15738, .support (SupportBatch57.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok6 (by rfl) (by rfl))⟩,
  ⟨15740, .support (SupportBatch57.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok6 (by rfl) (by rfl))⟩,
  ⟨15743, .support (SupportBatch57.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok6 (by rfl) (by rfl))⟩,
  ⟨15744, .support (SupportBatch57.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok7 (by rfl) (by rfl))⟩,
  ⟨15745, .support (SupportBatch57.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok7 (by rfl) (by rfl))⟩,
  ⟨15747, .support (SupportBatch57.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok7 (by rfl) (by rfl))⟩,
  ⟨15758, .support (SupportBatch57.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok7 (by rfl) (by rfl))⟩,
  ⟨15764, .support (SupportBatch57.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok8 (by rfl) (by rfl))⟩,
  ⟨15765, .support (SupportBatch57.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok8 (by rfl) (by rfl))⟩,
  ⟨15766, .support (SupportBatch57.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok8 (by rfl) (by rfl))⟩,
  ⟨15767, .support (SupportBatch57.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok8 (by rfl) (by rfl))⟩,
  ⟨15768, .support (SupportBatch57.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok9 (by rfl) (by rfl))⟩,
  ⟨15770, .support (SupportBatch57.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok9 (by rfl) (by rfl))⟩,
  ⟨15772, .support (SupportBatch57.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok9 (by rfl) (by rfl))⟩,
  ⟨15773, .support (SupportBatch57.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok9 (by rfl) (by rfl))⟩,
  ⟨15774, .support (SupportBatch57.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok10 (by rfl) (by rfl))⟩,
  ⟨15776, .support (SupportBatch57.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok10 (by rfl) (by rfl))⟩,
  ⟨15777, .support (SupportBatch57.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok10 (by rfl) (by rfl))⟩,
  ⟨15786, .support (SupportBatch57.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok10 (by rfl) (by rfl))⟩,
  ⟨15789, .support (SupportBatch57.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok11 (by rfl) (by rfl))⟩,
  ⟨15793, .support (SupportBatch57.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok11 (by rfl) (by rfl))⟩,
  ⟨15798, .support (SupportBatch57.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok11 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block272.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block272.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes272
