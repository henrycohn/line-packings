module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block276
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch57
public import LinePackings.Certificates.Cases.Order12.SupportBatch58

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes276
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15920, .support (SupportBatch57.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok35 (by rfl) (by rfl))⟩,
  ⟨15921, .support (SupportBatch57.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok35 (by rfl) (by rfl))⟩,
  ⟨15922, .support (SupportBatch57.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok35 (by rfl) (by rfl))⟩,
  ⟨15924, .support (SupportBatch58.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok0 (by rfl) (by rfl))⟩,
  ⟨15925, .support (SupportBatch58.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok0 (by rfl) (by rfl))⟩,
  ⟨15929, .support (SupportBatch58.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok0 (by rfl) (by rfl))⟩,
  ⟨15931, .support (SupportBatch58.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok0 (by rfl) (by rfl))⟩,
  ⟨15933, .support (SupportBatch58.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok1 (by rfl) (by rfl))⟩,
  ⟨15936, .support (SupportBatch58.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok1 (by rfl) (by rfl))⟩,
  ⟨15945, .support (SupportBatch58.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok3 (by rfl) (by rfl))⟩,
  ⟨15950, .support (SupportBatch58.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok4 (by rfl) (by rfl))⟩,
  ⟨15952, .support (SupportBatch58.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok4 (by rfl) (by rfl))⟩,
  ⟨15953, .support (SupportBatch58.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok5 (by rfl) (by rfl))⟩,
  ⟨15955, .support (SupportBatch58.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok5 (by rfl) (by rfl))⟩,
  ⟨15965, .support (SupportBatch58.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok5 (by rfl) (by rfl))⟩,
  ⟨15967, .support (SupportBatch58.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok6 (by rfl) (by rfl))⟩,
  ⟨15971, .support (SupportBatch58.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok6 (by rfl) (by rfl))⟩,
  ⟨15973, .support (SupportBatch58.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok6 (by rfl) (by rfl))⟩,
  ⟨15974, .support (SupportBatch58.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok6 (by rfl) (by rfl))⟩,
  ⟨15977, .support (SupportBatch58.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block276.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block276.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes276
