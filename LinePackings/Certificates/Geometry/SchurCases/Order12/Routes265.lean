module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block265
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch55
public import LinePackings.Certificates.Cases.Order12.SupportBatch56

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes265
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15444, .support (SupportBatch55.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok32 (by rfl) (by rfl))⟩,
  ⟨15446, .support (SupportBatch55.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok33 (by rfl) (by rfl))⟩,
  ⟨15447, .support (SupportBatch55.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok33 (by rfl) (by rfl))⟩,
  ⟨15448, .support (SupportBatch55.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok33 (by rfl) (by rfl))⟩,
  ⟨15449, .support (SupportBatch55.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok33 (by rfl) (by rfl))⟩,
  ⟨15451, .support (SupportBatch55.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok34 (by rfl) (by rfl))⟩,
  ⟨15452, .support (SupportBatch55.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok34 (by rfl) (by rfl))⟩,
  ⟨15453, .support (SupportBatch55.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok34 (by rfl) (by rfl))⟩,
  ⟨15456, .support (SupportBatch55.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok34 (by rfl) (by rfl))⟩,
  ⟨15458, .support (SupportBatch55.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok35 (by rfl) (by rfl))⟩,
  ⟨15459, .support (SupportBatch55.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok35 (by rfl) (by rfl))⟩,
  ⟨15462, .support (SupportBatch55.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok35 (by rfl) (by rfl))⟩,
  ⟨15463, .support (SupportBatch55.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok35 (by rfl) (by rfl))⟩,
  ⟨15464, .support (SupportBatch55.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok36 (by rfl) (by rfl))⟩,
  ⟨15465, .support (SupportBatch55.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok36 (by rfl) (by rfl))⟩,
  ⟨15467, .support (SupportBatch55.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok36 (by rfl) (by rfl))⟩,
  ⟨15469, .support (SupportBatch55.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok36 (by rfl) (by rfl))⟩,
  ⟨15478, .support (SupportBatch55.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok37 (by rfl) (by rfl))⟩,
  ⟨15480, .support (SupportBatch55.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok37 (by rfl) (by rfl))⟩,
  ⟨15482, .support (SupportBatch55.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok37 (by rfl) (by rfl))⟩,
  ⟨15487, .support (SupportBatch55.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok38 (by rfl) (by rfl))⟩,
  ⟨15488, .support (SupportBatch55.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok38 (by rfl) (by rfl))⟩,
  ⟨15489, .support (SupportBatch56.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok0 (by rfl) (by rfl))⟩,
  ⟨15490, .support (SupportBatch56.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok0 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block265.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block265.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes265
