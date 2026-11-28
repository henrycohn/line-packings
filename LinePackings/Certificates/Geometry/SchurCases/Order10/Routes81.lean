module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block81
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch8
public import LinePackings.Certificates.Cases.Order10.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes81
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨8796, .support (SupportBatch8.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok49 (by rfl) (by rfl))⟩,
  ⟨8999, .support (SupportBatch8.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok49 (by rfl) (by rfl))⟩,
  ⟨9006, .support (SupportBatch9.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok0 (by rfl) (by rfl))⟩,
  ⟨9007, .support (SupportBatch9.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok0 (by rfl) (by rfl))⟩,
  ⟨9014, .support (SupportBatch9.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok0 (by rfl) (by rfl))⟩,
  ⟨9018, .support (SupportBatch9.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok1 (by rfl) (by rfl))⟩,
  ⟨9075, .support (SupportBatch9.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok1 (by rfl) (by rfl))⟩,
  ⟨9083, .support (SupportBatch9.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok1 (by rfl) (by rfl))⟩,
  ⟨9084, .support (SupportBatch9.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok1 (by rfl) (by rfl))⟩,
  ⟨9100, .support (SupportBatch9.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok2 (by rfl) (by rfl))⟩,
  ⟨9101, .support (SupportBatch9.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok2 (by rfl) (by rfl))⟩,
  ⟨9121, .support (SupportBatch9.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok2 (by rfl) (by rfl))⟩,
  ⟨9126, .support (SupportBatch9.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok2 (by rfl) (by rfl))⟩,
  ⟨9159, .support (SupportBatch9.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok3 (by rfl) (by rfl))⟩,
  ⟨9202, .support (SupportBatch9.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok3 (by rfl) (by rfl))⟩,
  ⟨9207, .support (SupportBatch9.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok3 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block81.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block81.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes81
