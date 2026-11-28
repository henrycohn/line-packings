module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block305
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch63

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes305
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18058, .support (SupportBatch63.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok6 (by rfl) (by rfl))⟩,
  ⟨18059, .support (SupportBatch63.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok7 (by rfl) (by rfl))⟩,
  ⟨18060, .support (SupportBatch63.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok7 (by rfl) (by rfl))⟩,
  ⟨18061, .support (SupportBatch63.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok7 (by rfl) (by rfl))⟩,
  ⟨18063, .support (SupportBatch63.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok7 (by rfl) (by rfl))⟩,
  ⟨18065, .support (SupportBatch63.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok8 (by rfl) (by rfl))⟩,
  ⟨18066, .support (SupportBatch63.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok8 (by rfl) (by rfl))⟩,
  ⟨18067, .support (SupportBatch63.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok8 (by rfl) (by rfl))⟩,
  ⟨18071, .support (SupportBatch63.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok8 (by rfl) (by rfl))⟩,
  ⟨18074, .support (SupportBatch63.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok9 (by rfl) (by rfl))⟩,
  ⟨18077, .support (SupportBatch63.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok9 (by rfl) (by rfl))⟩,
  ⟨18078, .support (SupportBatch63.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok9 (by rfl) (by rfl))⟩,
  ⟨18086, .support (SupportBatch63.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok10 (by rfl) (by rfl))⟩,
  ⟨18088, .support (SupportBatch63.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok10 (by rfl) (by rfl))⟩,
  ⟨18089, .support (SupportBatch63.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok10 (by rfl) (by rfl))⟩,
  ⟨18090, .support (SupportBatch63.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok10 (by rfl) (by rfl))⟩,
  ⟨18091, .support (SupportBatch63.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok11 (by rfl) (by rfl))⟩,
  ⟨18092, .support (SupportBatch63.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok11 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block305.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block305.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes305
