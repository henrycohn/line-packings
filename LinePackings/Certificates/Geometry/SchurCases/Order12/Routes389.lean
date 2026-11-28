module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block389
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch76

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes389
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨21755, .support (SupportBatch76.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok16 (by rfl) (by rfl))⟩,
  ⟨21759, .support (SupportBatch76.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok16 (by rfl) (by rfl))⟩,
  ⟨21760, .support (SupportBatch76.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok16 (by rfl) (by rfl))⟩,
  ⟨21761, .support (SupportBatch76.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok16 (by rfl) (by rfl))⟩,
  ⟨21762, .support (SupportBatch76.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok17 (by rfl) (by rfl))⟩,
  ⟨21765, .support (SupportBatch76.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok17 (by rfl) (by rfl))⟩,
  ⟨21766, .support (SupportBatch76.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok17 (by rfl) (by rfl))⟩,
  ⟨21767, .support (SupportBatch76.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok17 (by rfl) (by rfl))⟩,
  ⟨21768, .support (SupportBatch76.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok18 (by rfl) (by rfl))⟩,
  ⟨21769, .support (SupportBatch76.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok18 (by rfl) (by rfl))⟩,
  ⟨21770, .support (SupportBatch76.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok18 (by rfl) (by rfl))⟩,
  ⟨21771, .support (SupportBatch76.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok18 (by rfl) (by rfl))⟩,
  ⟨21773, .support (SupportBatch76.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok19 (by rfl) (by rfl))⟩,
  ⟨21774, .support (SupportBatch76.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok19 (by rfl) (by rfl))⟩,
  ⟨21775, .support (SupportBatch76.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok19 (by rfl) (by rfl))⟩,
  ⟨21776, .support (SupportBatch76.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok19 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block389.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block389.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes389
