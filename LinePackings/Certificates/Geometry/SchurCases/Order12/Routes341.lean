module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block341
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch68
public import LinePackings.Certificates.Cases.Order12.SupportBatch69

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes341
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19211, .support (SupportBatch68.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok29 (by rfl) (by rfl))⟩,
  ⟨19212, .support (SupportBatch68.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok29 (by rfl) (by rfl))⟩,
  ⟨19213, .support (SupportBatch68.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok29 (by rfl) (by rfl))⟩,
  ⟨19214, .support (SupportBatch68.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok30 (by rfl) (by rfl))⟩,
  ⟨19215, .support (SupportBatch68.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok30 (by rfl) (by rfl))⟩,
  ⟨19220, .support (SupportBatch68.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok30 (by rfl) (by rfl))⟩,
  ⟨19221, .support (SupportBatch68.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok30 (by rfl) (by rfl))⟩,
  ⟨19222, .support (SupportBatch68.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok31 (by rfl) (by rfl))⟩,
  ⟨19224, .support (SupportBatch68.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok31 (by rfl) (by rfl))⟩,
  ⟨19227, .support (SupportBatch68.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok31 (by rfl) (by rfl))⟩,
  ⟨19228, .support (SupportBatch68.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok31 (by rfl) (by rfl))⟩,
  ⟨19229, .support (SupportBatch68.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok32 (by rfl) (by rfl))⟩,
  ⟨19230, .support (SupportBatch68.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok32 (by rfl) (by rfl))⟩,
  ⟨19231, .support (SupportBatch68.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok32 (by rfl) (by rfl))⟩,
  ⟨19232, .support (SupportBatch68.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok32 (by rfl) (by rfl))⟩,
  ⟨19233, .support (SupportBatch68.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok33 (by rfl) (by rfl))⟩,
  ⟨19234, .support (SupportBatch68.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok33 (by rfl) (by rfl))⟩,
  ⟨19235, .support (SupportBatch68.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok33 (by rfl) (by rfl))⟩,
  ⟨19236, .support (SupportBatch68.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok33 (by rfl) (by rfl))⟩,
  ⟨19237, .support (SupportBatch68.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok34 (by rfl) (by rfl))⟩,
  ⟨19238, .support (SupportBatch69.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok0 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block341.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block341.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes341
