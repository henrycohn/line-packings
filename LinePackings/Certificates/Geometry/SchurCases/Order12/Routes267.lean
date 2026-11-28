module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block267
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch56

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes267
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15557, .support (SupportBatch56.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok7 (by rfl) (by rfl))⟩,
  ⟨15558, .support (SupportBatch56.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok7 (by rfl) (by rfl))⟩,
  ⟨15559, .support (SupportBatch56.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok7 (by rfl) (by rfl))⟩,
  ⟨15560, .support (SupportBatch56.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok8 (by rfl) (by rfl))⟩,
  ⟨15561, .support (SupportBatch56.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok8 (by rfl) (by rfl))⟩,
  ⟨15563, .support (SupportBatch56.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok8 (by rfl) (by rfl))⟩,
  ⟨15564, .support (SupportBatch56.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok8 (by rfl) (by rfl))⟩,
  ⟨15571, .support (SupportBatch56.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok9 (by rfl) (by rfl))⟩,
  ⟨15573, .support (SupportBatch56.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok9 (by rfl) (by rfl))⟩,
  ⟨15575, .support (SupportBatch56.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok10 (by rfl) (by rfl))⟩,
  ⟨15576, .support (SupportBatch56.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok10 (by rfl) (by rfl))⟩,
  ⟨15577, .support (SupportBatch56.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok10 (by rfl) (by rfl))⟩,
  ⟨15578, .support (SupportBatch56.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok10 (by rfl) (by rfl))⟩,
  ⟨15579, .support (SupportBatch56.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok11 (by rfl) (by rfl))⟩,
  ⟨15580, .support (SupportBatch56.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok11 (by rfl) (by rfl))⟩,
  ⟨15581, .support (SupportBatch56.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok11 (by rfl) (by rfl))⟩,
  ⟨15582, .support (SupportBatch56.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok11 (by rfl) (by rfl))⟩,
  ⟨15584, .support (SupportBatch56.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok12 (by rfl) (by rfl))⟩,
  ⟨15585, .support (SupportBatch56.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok12 (by rfl) (by rfl))⟩,
  ⟨15586, .support (SupportBatch56.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok12 (by rfl) (by rfl))⟩,
  ⟨15587, .support (SupportBatch56.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok12 (by rfl) (by rfl))⟩,
  ⟨15588, .support (SupportBatch56.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok13 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block267.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block267.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes267
