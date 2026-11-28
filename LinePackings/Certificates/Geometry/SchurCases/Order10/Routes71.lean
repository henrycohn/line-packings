module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block71
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch7
public import LinePackings.Certificates.Cases.Order10.SupportBatch8

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes71
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨6840, .support (SupportBatch7.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok49 (by rfl) (by rfl))⟩,
  ⟨6844, .support (SupportBatch7.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok49 (by rfl) (by rfl))⟩,
  ⟨6845, .support (SupportBatch8.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok0 (by rfl) (by rfl))⟩,
  ⟨6847, .support (SupportBatch8.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok0 (by rfl) (by rfl))⟩,
  ⟨6849, .support (SupportBatch8.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok0 (by rfl) (by rfl))⟩,
  ⟨6860, .support (SupportBatch8.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok1 (by rfl) (by rfl))⟩,
  ⟨6886, .support (SupportBatch8.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok1 (by rfl) (by rfl))⟩,
  ⟨6895, .support (SupportBatch8.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok1 (by rfl) (by rfl))⟩,
  ⟨6897, .support (SupportBatch8.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok1 (by rfl) (by rfl))⟩,
  ⟨6901, .support (SupportBatch8.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok2 (by rfl) (by rfl))⟩,
  ⟨6903, .support (SupportBatch8.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok2 (by rfl) (by rfl))⟩,
  ⟨6905, .support (SupportBatch8.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok2 (by rfl) (by rfl))⟩,
  ⟨6906, .support (SupportBatch8.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok2 (by rfl) (by rfl))⟩,
  ⟨6907, .support (SupportBatch8.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok3 (by rfl) (by rfl))⟩,
  ⟨6908, .support (SupportBatch8.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok3 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block71.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block71.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes71
