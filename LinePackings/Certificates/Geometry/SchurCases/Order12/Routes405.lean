module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block405
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch79

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes405
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨22583, .support (SupportBatch79.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch79.ok11 (by rfl) (by rfl))⟩,
  ⟨22585, .support (SupportBatch79.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch79.ok11 (by rfl) (by rfl))⟩,
  ⟨22601, .support (SupportBatch79.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch79.ok12 (by rfl) (by rfl))⟩,
  ⟨22642, .support (SupportBatch79.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch79.ok17 (by rfl) (by rfl))⟩,
  ⟨22664, .support (SupportBatch79.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch79.ok19 (by rfl) (by rfl))⟩,
  ⟨22665, .support (SupportBatch79.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch79.ok20 (by rfl) (by rfl))⟩,
  ⟨22669, .support (SupportBatch79.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch79.ok20 (by rfl) (by rfl))⟩,
  ⟨22676, .support (SupportBatch79.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch79.ok20 (by rfl) (by rfl))⟩,
  ⟨22677, .support (SupportBatch79.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch79.ok21 (by rfl) (by rfl))⟩,
  ⟨22678, .support (SupportBatch79.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch79.ok21 (by rfl) (by rfl))⟩,
  ⟨22679, .support (SupportBatch79.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch79.ok21 (by rfl) (by rfl))⟩,
  ⟨22680, .support (SupportBatch79.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch79.ok21 (by rfl) (by rfl))⟩,
  ⟨22683, .support (SupportBatch79.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch79.ok22 (by rfl) (by rfl))⟩,
  ⟨22684, .support (SupportBatch79.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch79.ok22 (by rfl) (by rfl))⟩,
  ⟨22686, .support (SupportBatch79.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch79.ok22 (by rfl) (by rfl))⟩,
  ⟨22687, .support (SupportBatch79.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch79.ok22 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block405.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block405.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes405
