module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block298
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch62

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes298
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨17759, .support (SupportBatch62.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok2 (by rfl) (by rfl))⟩,
  ⟨17760, .support (SupportBatch62.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok2 (by rfl) (by rfl))⟩,
  ⟨17761, .support (SupportBatch62.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok3 (by rfl) (by rfl))⟩,
  ⟨17762, .support (SupportBatch62.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok3 (by rfl) (by rfl))⟩,
  ⟨17763, .support (SupportBatch62.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok3 (by rfl) (by rfl))⟩,
  ⟨17764, .support (SupportBatch62.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok3 (by rfl) (by rfl))⟩,
  ⟨17765, .support (SupportBatch62.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok4 (by rfl) (by rfl))⟩,
  ⟨17766, .support (SupportBatch62.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok4 (by rfl) (by rfl))⟩,
  ⟨17767, .support (SupportBatch62.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok4 (by rfl) (by rfl))⟩,
  ⟨17768, .support (SupportBatch62.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok4 (by rfl) (by rfl))⟩,
  ⟨17770, .support (SupportBatch62.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok5 (by rfl) (by rfl))⟩,
  ⟨17771, .support (SupportBatch62.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok5 (by rfl) (by rfl))⟩,
  ⟨17776, .support (SupportBatch62.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok5 (by rfl) (by rfl))⟩,
  ⟨17778, .support (SupportBatch62.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok5 (by rfl) (by rfl))⟩,
  ⟨17780, .support (SupportBatch62.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok6 (by rfl) (by rfl))⟩,
  ⟨17782, .support (SupportBatch62.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok6 (by rfl) (by rfl))⟩,
  ⟨17785, .support (SupportBatch62.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok6 (by rfl) (by rfl))⟩,
  ⟨17786, .support (SupportBatch62.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok6 (by rfl) (by rfl))⟩,
  ⟨17788, .support (SupportBatch62.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block298.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block298.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes298
