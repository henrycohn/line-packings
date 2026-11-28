module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block83
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes83
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨9877, .support (SupportBatch9.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok9 (by rfl) (by rfl))⟩,
  ⟨9883, .support (SupportBatch9.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok9 (by rfl) (by rfl))⟩,
  ⟨9884, .support (SupportBatch9.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok9 (by rfl) (by rfl))⟩,
  ⟨9888, .support (SupportBatch9.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok9 (by rfl) (by rfl))⟩,
  ⟨9894, .support (SupportBatch9.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok10 (by rfl) (by rfl))⟩,
  ⟨9896, .support (SupportBatch9.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok10 (by rfl) (by rfl))⟩,
  ⟨9916, .support (SupportBatch9.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok10 (by rfl) (by rfl))⟩,
  ⟨9920, .support (SupportBatch9.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok11 (by rfl) (by rfl))⟩,
  ⟨9921, .support (SupportBatch9.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok11 (by rfl) (by rfl))⟩,
  ⟨9948, .support (SupportBatch9.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok11 (by rfl) (by rfl))⟩,
  ⟨10033, .support (SupportBatch9.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok11 (by rfl) (by rfl))⟩,
  ⟨10158, .support (SupportBatch9.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok12 (by rfl) (by rfl))⟩,
  ⟨10211, .support (SupportBatch9.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok12 (by rfl) (by rfl))⟩,
  ⟨10222, .support (SupportBatch9.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok12 (by rfl) (by rfl))⟩,
  ⟨10223, .support (SupportBatch9.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok12 (by rfl) (by rfl))⟩,
  ⟨10347, .support (SupportBatch9.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok13 (by rfl) (by rfl))⟩,
  ⟨10358, .support (SupportBatch9.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok13 (by rfl) (by rfl))⟩,
  ⟨10360, .support (SupportBatch9.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok13 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block83.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block83.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes83
