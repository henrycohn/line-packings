module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block310
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch64

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes310
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18209, .support (SupportBatch64.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok1 (by rfl) (by rfl))⟩,
  ⟨18211, .support (SupportBatch64.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok1 (by rfl) (by rfl))⟩,
  ⟨18212, .support (SupportBatch64.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok1 (by rfl) (by rfl))⟩,
  ⟨18213, .support (SupportBatch64.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok1 (by rfl) (by rfl))⟩,
  ⟨18214, .support (SupportBatch64.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok2 (by rfl) (by rfl))⟩,
  ⟨18215, .support (SupportBatch64.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok2 (by rfl) (by rfl))⟩,
  ⟨18216, .support (SupportBatch64.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok2 (by rfl) (by rfl))⟩,
  ⟨18220, .support (SupportBatch64.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok2 (by rfl) (by rfl))⟩,
  ⟨18221, .support (SupportBatch64.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok3 (by rfl) (by rfl))⟩,
  ⟨18222, .support (SupportBatch64.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok3 (by rfl) (by rfl))⟩,
  ⟨18223, .support (SupportBatch64.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok3 (by rfl) (by rfl))⟩,
  ⟨18225, .support (SupportBatch64.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok3 (by rfl) (by rfl))⟩,
  ⟨18227, .support (SupportBatch64.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok4 (by rfl) (by rfl))⟩,
  ⟨18229, .support (SupportBatch64.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok4 (by rfl) (by rfl))⟩,
  ⟨18230, .support (SupportBatch64.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok4 (by rfl) (by rfl))⟩,
  ⟨18231, .support (SupportBatch64.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok4 (by rfl) (by rfl))⟩,
  ⟨18232, .support (SupportBatch64.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok5 (by rfl) (by rfl))⟩,
  ⟨18235, .support (SupportBatch64.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok5 (by rfl) (by rfl))⟩,
  ⟨18236, .support (SupportBatch64.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok5 (by rfl) (by rfl))⟩,
  ⟨18237, .support (SupportBatch64.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok5 (by rfl) (by rfl))⟩,
  ⟨18238, .support (SupportBatch64.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok6 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block310.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block310.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes310
