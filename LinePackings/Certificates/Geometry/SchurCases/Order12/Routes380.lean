module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block380
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch74
public import LinePackings.Certificates.Cases.Order12.SupportBatch75

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes380
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨21158, .support (SupportBatch74.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok46 (by rfl) (by rfl))⟩,
  ⟨21160, .support (SupportBatch75.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok0 (by rfl) (by rfl))⟩,
  ⟨21165, .support (SupportBatch75.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok0 (by rfl) (by rfl))⟩,
  ⟨21167, .support (SupportBatch75.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok0 (by rfl) (by rfl))⟩,
  ⟨21168, .support (SupportBatch75.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok0 (by rfl) (by rfl))⟩,
  ⟨21169, .support (SupportBatch75.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok1 (by rfl) (by rfl))⟩,
  ⟨21170, .support (SupportBatch75.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok1 (by rfl) (by rfl))⟩,
  ⟨21183, .support (SupportBatch75.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok1 (by rfl) (by rfl))⟩,
  ⟨21189, .support (SupportBatch75.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok1 (by rfl) (by rfl))⟩,
  ⟨21193, .support (SupportBatch75.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok2 (by rfl) (by rfl))⟩,
  ⟨21195, .support (SupportBatch75.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok2 (by rfl) (by rfl))⟩,
  ⟨21197, .support (SupportBatch75.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok2 (by rfl) (by rfl))⟩,
  ⟨21202, .support (SupportBatch75.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok2 (by rfl) (by rfl))⟩,
  ⟨21204, .support (SupportBatch75.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok3 (by rfl) (by rfl))⟩,
  ⟨21206, .support (SupportBatch75.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok3 (by rfl) (by rfl))⟩,
  ⟨21211, .support (SupportBatch75.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok3 (by rfl) (by rfl))⟩,
  ⟨21212, .support (SupportBatch75.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok3 (by rfl) (by rfl))⟩,
  ⟨21228, .support (SupportBatch75.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok4 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block380.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block380.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes380
