module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block311
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch64

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes311
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18239, .support (SupportBatch64.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok6 (by rfl) (by rfl))⟩,
  ⟨18240, .support (SupportBatch64.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok6 (by rfl) (by rfl))⟩,
  ⟨18241, .support (SupportBatch64.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok6 (by rfl) (by rfl))⟩,
  ⟨18242, .support (SupportBatch64.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok7 (by rfl) (by rfl))⟩,
  ⟨18243, .support (SupportBatch64.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok7 (by rfl) (by rfl))⟩,
  ⟨18244, .support (SupportBatch64.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok7 (by rfl) (by rfl))⟩,
  ⟨18245, .support (SupportBatch64.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok7 (by rfl) (by rfl))⟩,
  ⟨18246, .support (SupportBatch64.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok8 (by rfl) (by rfl))⟩,
  ⟨18247, .support (SupportBatch64.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok8 (by rfl) (by rfl))⟩,
  ⟨18248, .support (SupportBatch64.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok8 (by rfl) (by rfl))⟩,
  ⟨18249, .support (SupportBatch64.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok8 (by rfl) (by rfl))⟩,
  ⟨18250, .support (SupportBatch64.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok9 (by rfl) (by rfl))⟩,
  ⟨18251, .support (SupportBatch64.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok9 (by rfl) (by rfl))⟩,
  ⟨18252, .support (SupportBatch64.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok9 (by rfl) (by rfl))⟩,
  ⟨18254, .support (SupportBatch64.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok9 (by rfl) (by rfl))⟩,
  ⟨18255, .support (SupportBatch64.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok10 (by rfl) (by rfl))⟩,
  ⟨18256, .support (SupportBatch64.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok10 (by rfl) (by rfl))⟩,
  ⟨18258, .support (SupportBatch64.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok10 (by rfl) (by rfl))⟩,
  ⟨18259, .support (SupportBatch64.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok10 (by rfl) (by rfl))⟩,
  ⟨18261, .support (SupportBatch64.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok11 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block311.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block311.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes311
