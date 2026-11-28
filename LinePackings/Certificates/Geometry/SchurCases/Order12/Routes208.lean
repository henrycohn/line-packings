module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block208
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch45

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes208
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12197, .support (SupportBatch45.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok0 (by rfl) (by rfl))⟩,
  ⟨12198, .support (SupportBatch45.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok0 (by rfl) (by rfl))⟩,
  ⟨12199, .support (SupportBatch45.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok0 (by rfl) (by rfl))⟩,
  ⟨12200, .support (SupportBatch45.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok0 (by rfl) (by rfl))⟩,
  ⟨12201, .support (SupportBatch45.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok1 (by rfl) (by rfl))⟩,
  ⟨12202, .support (SupportBatch45.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok1 (by rfl) (by rfl))⟩,
  ⟨12203, .support (SupportBatch45.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok1 (by rfl) (by rfl))⟩,
  ⟨12204, .support (SupportBatch45.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok1 (by rfl) (by rfl))⟩,
  ⟨12205, .support (SupportBatch45.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok2 (by rfl) (by rfl))⟩,
  ⟨12206, .support (SupportBatch45.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok2 (by rfl) (by rfl))⟩,
  ⟨12207, .support (SupportBatch45.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok2 (by rfl) (by rfl))⟩,
  ⟨12208, .support (SupportBatch45.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok2 (by rfl) (by rfl))⟩,
  ⟨12209, .support (SupportBatch45.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok3 (by rfl) (by rfl))⟩,
  ⟨12212, .support (SupportBatch45.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok3 (by rfl) (by rfl))⟩,
  ⟨12213, .support (SupportBatch45.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok3 (by rfl) (by rfl))⟩,
  ⟨12215, .support (SupportBatch45.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok3 (by rfl) (by rfl))⟩,
  ⟨12216, .support (SupportBatch45.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok4 (by rfl) (by rfl))⟩,
  ⟨12217, .support (SupportBatch45.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok4 (by rfl) (by rfl))⟩,
  ⟨12218, .support (SupportBatch45.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok4 (by rfl) (by rfl))⟩,
  ⟨12219, .support (SupportBatch45.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok4 (by rfl) (by rfl))⟩,
  ⟨12221, .support (SupportBatch45.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok5 (by rfl) (by rfl))⟩,
  ⟨12222, .support (SupportBatch45.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok5 (by rfl) (by rfl))⟩,
  ⟨12224, .support (SupportBatch45.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok5 (by rfl) (by rfl))⟩,
  ⟨12225, .support (SupportBatch45.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok5 (by rfl) (by rfl))⟩,
  ⟨12226, .support (SupportBatch45.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok6 (by rfl) (by rfl))⟩,
  ⟨12227, .support (SupportBatch45.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok6 (by rfl) (by rfl))⟩,
  ⟨12228, .support (SupportBatch45.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok6 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block208.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block208.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes208
