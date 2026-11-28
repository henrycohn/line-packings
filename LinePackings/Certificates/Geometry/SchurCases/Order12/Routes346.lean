module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block346
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch69

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes346
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19387, .support (SupportBatch69.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok23 (by rfl) (by rfl))⟩,
  ⟨19395, .support (SupportBatch69.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok23 (by rfl) (by rfl))⟩,
  ⟨19399, .support (SupportBatch69.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok24 (by rfl) (by rfl))⟩,
  ⟨19400, .support (SupportBatch69.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok24 (by rfl) (by rfl))⟩,
  ⟨19402, .support (SupportBatch69.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok24 (by rfl) (by rfl))⟩,
  ⟨19404, .support (SupportBatch69.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok24 (by rfl) (by rfl))⟩,
  ⟨19406, .support (SupportBatch69.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok25 (by rfl) (by rfl))⟩,
  ⟨19408, .support (SupportBatch69.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok25 (by rfl) (by rfl))⟩,
  ⟨19410, .support (SupportBatch69.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok25 (by rfl) (by rfl))⟩,
  ⟨19413, .support (SupportBatch69.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok25 (by rfl) (by rfl))⟩,
  ⟨19414, .support (SupportBatch69.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok26 (by rfl) (by rfl))⟩,
  ⟨19417, .support (SupportBatch69.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok26 (by rfl) (by rfl))⟩,
  ⟨19423, .support (SupportBatch69.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok26 (by rfl) (by rfl))⟩,
  ⟨19424, .support (SupportBatch69.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok26 (by rfl) (by rfl))⟩,
  ⟨19428, .support (SupportBatch69.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok27 (by rfl) (by rfl))⟩,
  ⟨19430, .support (SupportBatch69.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok27 (by rfl) (by rfl))⟩,
  ⟨19440, .support (SupportBatch69.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok27 (by rfl) (by rfl))⟩,
  ⟨19441, .support (SupportBatch69.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok27 (by rfl) (by rfl))⟩,
  ⟨19445, .support (SupportBatch69.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok28 (by rfl) (by rfl))⟩,
  ⟨19447, .support (SupportBatch69.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok28 (by rfl) (by rfl))⟩,
  ⟨19470, .support (SupportBatch69.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok28 (by rfl) (by rfl))⟩,
  ⟨19473, .support (SupportBatch69.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok28 (by rfl) (by rfl))⟩,
  ⟨19478, .support (SupportBatch69.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok29 (by rfl) (by rfl))⟩,
  ⟨19479, .support (SupportBatch69.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok29 (by rfl) (by rfl))⟩,
  ⟨19481, .support (SupportBatch69.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block346.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block346.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes346
