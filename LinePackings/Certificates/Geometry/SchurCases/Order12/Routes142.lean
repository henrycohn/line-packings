module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block142
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch32
public import LinePackings.Certificates.Cases.Order12.SupportBatch33

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes142
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9183, .support (SupportBatch32.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok42 (by rfl) (by rfl))⟩,
  ⟨9184, .support (SupportBatch32.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok42 (by rfl) (by rfl))⟩,
  ⟨9185, .support (SupportBatch32.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok42 (by rfl) (by rfl))⟩,
  ⟨9186, .support (SupportBatch32.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok43 (by rfl) (by rfl))⟩,
  ⟨9187, .support (SupportBatch32.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok43 (by rfl) (by rfl))⟩,
  ⟨9188, .support (SupportBatch32.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok43 (by rfl) (by rfl))⟩,
  ⟨9189, .support (SupportBatch32.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok43 (by rfl) (by rfl))⟩,
  ⟨9190, .support (SupportBatch32.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok44 (by rfl) (by rfl))⟩,
  ⟨9191, .support (SupportBatch32.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok44 (by rfl) (by rfl))⟩,
  ⟨9192, .support (SupportBatch32.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok44 (by rfl) (by rfl))⟩,
  ⟨9194, .support (SupportBatch32.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok44 (by rfl) (by rfl))⟩,
  ⟨9196, .support (SupportBatch32.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok45 (by rfl) (by rfl))⟩,
  ⟨9197, .support (SupportBatch32.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok45 (by rfl) (by rfl))⟩,
  ⟨9198, .support (SupportBatch32.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok45 (by rfl) (by rfl))⟩,
  ⟨9199, .support (SupportBatch32.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok45 (by rfl) (by rfl))⟩,
  ⟨9200, .support (SupportBatch32.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok46 (by rfl) (by rfl))⟩,
  ⟨9202, .support (SupportBatch32.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok46 (by rfl) (by rfl))⟩,
  ⟨9203, .support (SupportBatch32.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok46 (by rfl) (by rfl))⟩,
  ⟨9205, .support (SupportBatch32.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok46 (by rfl) (by rfl))⟩,
  ⟨9206, .support (SupportBatch32.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok47 (by rfl) (by rfl))⟩,
  ⟨9208, .support (SupportBatch33.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok0 (by rfl) (by rfl))⟩,
  ⟨9209, .support (SupportBatch33.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok0 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block142.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block142.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes142
