module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block143
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch33

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes143
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9210, .support (SupportBatch33.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok0 (by rfl) (by rfl))⟩,
  ⟨9211, .support (SupportBatch33.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok0 (by rfl) (by rfl))⟩,
  ⟨9212, .support (SupportBatch33.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok1 (by rfl) (by rfl))⟩,
  ⟨9214, .support (SupportBatch33.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok1 (by rfl) (by rfl))⟩,
  ⟨9215, .support (SupportBatch33.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok1 (by rfl) (by rfl))⟩,
  ⟨9216, .support (SupportBatch33.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok1 (by rfl) (by rfl))⟩,
  ⟨9217, .support (SupportBatch33.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok2 (by rfl) (by rfl))⟩,
  ⟨9218, .support (SupportBatch33.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok2 (by rfl) (by rfl))⟩,
  ⟨9219, .support (SupportBatch33.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok2 (by rfl) (by rfl))⟩,
  ⟨9220, .support (SupportBatch33.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok2 (by rfl) (by rfl))⟩,
  ⟨9221, .support (SupportBatch33.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok3 (by rfl) (by rfl))⟩,
  ⟨9222, .support (SupportBatch33.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok3 (by rfl) (by rfl))⟩,
  ⟨9223, .support (SupportBatch33.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok3 (by rfl) (by rfl))⟩,
  ⟨9225, .support (SupportBatch33.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok3 (by rfl) (by rfl))⟩,
  ⟨9226, .support (SupportBatch33.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok4 (by rfl) (by rfl))⟩,
  ⟨9227, .support (SupportBatch33.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok4 (by rfl) (by rfl))⟩,
  ⟨9228, .support (SupportBatch33.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok4 (by rfl) (by rfl))⟩,
  ⟨9229, .support (SupportBatch33.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok4 (by rfl) (by rfl))⟩,
  ⟨9230, .support (SupportBatch33.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok5 (by rfl) (by rfl))⟩,
  ⟨9232, .support (SupportBatch33.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok5 (by rfl) (by rfl))⟩,
  ⟨9236, .support (SupportBatch33.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok5 (by rfl) (by rfl))⟩,
  ⟨9238, .support (SupportBatch33.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok5 (by rfl) (by rfl))⟩,
  ⟨9239, .support (SupportBatch33.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok6 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block143.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block143.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes143
