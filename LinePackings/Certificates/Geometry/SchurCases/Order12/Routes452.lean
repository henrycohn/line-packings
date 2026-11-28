module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block452
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch89

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes452
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨27324, .support (SupportBatch89.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch89.ok1 (by rfl) (by rfl))⟩,
  ⟨27325, .support (SupportBatch89.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch89.ok1 (by rfl) (by rfl))⟩,
  ⟨27326, .support (SupportBatch89.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch89.ok1 (by rfl) (by rfl))⟩,
  ⟨27327, .support (SupportBatch89.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok1 (by rfl) (by rfl))⟩,
  ⟨27330, .support (SupportBatch89.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch89.ok2 (by rfl) (by rfl))⟩,
  ⟨27331, .support (SupportBatch89.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch89.ok2 (by rfl) (by rfl))⟩,
  ⟨27332, .support (SupportBatch89.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch89.ok2 (by rfl) (by rfl))⟩,
  ⟨27334, .support (SupportBatch89.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok2 (by rfl) (by rfl))⟩,
  ⟨27340, .support (SupportBatch89.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch89.ok3 (by rfl) (by rfl))⟩,
  ⟨27341, .support (SupportBatch89.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch89.ok3 (by rfl) (by rfl))⟩,
  ⟨27342, .support (SupportBatch89.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch89.ok3 (by rfl) (by rfl))⟩,
  ⟨27346, .support (SupportBatch89.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok3 (by rfl) (by rfl))⟩,
  ⟨27349, .support (SupportBatch89.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch89.ok4 (by rfl) (by rfl))⟩,
  ⟨27352, .support (SupportBatch89.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch89.ok4 (by rfl) (by rfl))⟩,
  ⟨27355, .support (SupportBatch89.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch89.ok4 (by rfl) (by rfl))⟩,
  ⟨27356, .support (SupportBatch89.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok4 (by rfl) (by rfl))⟩,
  ⟨27357, .support (SupportBatch89.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch89.ok5 (by rfl) (by rfl))⟩,
  ⟨27358, .support (SupportBatch89.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch89.ok5 (by rfl) (by rfl))⟩,
  ⟨27360, .support (SupportBatch89.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch89.ok5 (by rfl) (by rfl))⟩,
  ⟨27365, .support (SupportBatch89.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block452.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block452.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes452
