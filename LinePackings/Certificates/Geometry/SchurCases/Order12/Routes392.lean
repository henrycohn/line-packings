module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block392
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch77

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes392
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨21948, .support (SupportBatch77.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch77.ok8 (by rfl) (by rfl))⟩,
  ⟨21949, .support (SupportBatch77.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch77.ok9 (by rfl) (by rfl))⟩,
  ⟨21953, .support (SupportBatch77.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch77.ok9 (by rfl) (by rfl))⟩,
  ⟨21962, .support (SupportBatch77.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch77.ok9 (by rfl) (by rfl))⟩,
  ⟨21963, .support (SupportBatch77.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch77.ok9 (by rfl) (by rfl))⟩,
  ⟨21964, .support (SupportBatch77.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch77.ok10 (by rfl) (by rfl))⟩,
  ⟨21966, .support (SupportBatch77.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch77.ok10 (by rfl) (by rfl))⟩,
  ⟨21968, .support (SupportBatch77.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch77.ok10 (by rfl) (by rfl))⟩,
  ⟨21969, .support (SupportBatch77.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch77.ok10 (by rfl) (by rfl))⟩,
  ⟨21976, .support (SupportBatch77.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch77.ok11 (by rfl) (by rfl))⟩,
  ⟨21977, .support (SupportBatch77.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch77.ok11 (by rfl) (by rfl))⟩,
  ⟨21978, .support (SupportBatch77.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch77.ok11 (by rfl) (by rfl))⟩,
  ⟨21979, .support (SupportBatch77.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch77.ok11 (by rfl) (by rfl))⟩,
  ⟨21986, .support (SupportBatch77.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch77.ok13 (by rfl) (by rfl))⟩,
  ⟨21989, .support (SupportBatch77.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch77.ok13 (by rfl) (by rfl))⟩,
  ⟨21992, .support (SupportBatch77.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch77.ok13 (by rfl) (by rfl))⟩,
  ⟨21996, .support (SupportBatch77.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch77.ok14 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block392.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block392.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes392
