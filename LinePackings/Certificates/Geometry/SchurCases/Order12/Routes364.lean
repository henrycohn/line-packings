module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block364
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch72

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes364
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨20084, .support (SupportBatch72.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok24 (by rfl) (by rfl))⟩,
  ⟨20085, .support (SupportBatch72.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok25 (by rfl) (by rfl))⟩,
  ⟨20086, .support (SupportBatch72.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok25 (by rfl) (by rfl))⟩,
  ⟨20089, .support (SupportBatch72.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok25 (by rfl) (by rfl))⟩,
  ⟨20090, .support (SupportBatch72.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok25 (by rfl) (by rfl))⟩,
  ⟨20091, .support (SupportBatch72.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok26 (by rfl) (by rfl))⟩,
  ⟨20093, .support (SupportBatch72.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok26 (by rfl) (by rfl))⟩,
  ⟨20095, .support (SupportBatch72.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok26 (by rfl) (by rfl))⟩,
  ⟨20096, .support (SupportBatch72.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok26 (by rfl) (by rfl))⟩,
  ⟨20097, .support (SupportBatch72.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok27 (by rfl) (by rfl))⟩,
  ⟨20101, .support (SupportBatch72.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok27 (by rfl) (by rfl))⟩,
  ⟨20102, .support (SupportBatch72.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok27 (by rfl) (by rfl))⟩,
  ⟨20108, .support (SupportBatch72.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok28 (by rfl) (by rfl))⟩,
  ⟨20121, .support (SupportBatch72.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok28 (by rfl) (by rfl))⟩,
  ⟨20123, .support (SupportBatch72.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok28 (by rfl) (by rfl))⟩,
  ⟨20128, .support (SupportBatch72.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok28 (by rfl) (by rfl))⟩,
  ⟨20130, .support (SupportBatch72.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok29 (by rfl) (by rfl))⟩,
  ⟨20141, .support (SupportBatch72.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block364.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block364.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes364
