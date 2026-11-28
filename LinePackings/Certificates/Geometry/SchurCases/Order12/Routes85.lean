module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block85
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch20

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes85
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5760, .support (SupportBatch20.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok35 (by rfl) (by rfl))⟩,
  ⟨5762, .support (SupportBatch20.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok35 (by rfl) (by rfl))⟩,
  ⟨5763, .support (SupportBatch20.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok35 (by rfl) (by rfl))⟩,
  ⟨5764, .support (SupportBatch20.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok36 (by rfl) (by rfl))⟩,
  ⟨5766, .support (SupportBatch20.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok36 (by rfl) (by rfl))⟩,
  ⟨5768, .positive (stress1Chunk_sound StressBatch1.ok9 5768 (by decide))⟩,
  ⟨5769, .support (SupportBatch20.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok36 (by rfl) (by rfl))⟩,
  ⟨5770, .support (SupportBatch20.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok36 (by rfl) (by rfl))⟩,
  ⟨5771, .support (SupportBatch20.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok37 (by rfl) (by rfl))⟩,
  ⟨5772, .support (SupportBatch20.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok37 (by rfl) (by rfl))⟩,
  ⟨5773, .positive (stress1Chunk_sound StressBatch1.ok9 5773 (by decide))⟩,
  ⟨5774, .positive (stress1Chunk_sound StressBatch1.ok9 5774 (by decide))⟩,
  ⟨5775, .support (SupportBatch20.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok37 (by rfl) (by rfl))⟩,
  ⟨5776, .support (SupportBatch20.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok37 (by rfl) (by rfl))⟩,
  ⟨5777, .support (SupportBatch20.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok38 (by rfl) (by rfl))⟩,
  ⟨5778, .support (SupportBatch20.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok38 (by rfl) (by rfl))⟩,
  ⟨5779, .support (SupportBatch20.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok38 (by rfl) (by rfl))⟩,
  ⟨5780, .support (SupportBatch20.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok38 (by rfl) (by rfl))⟩,
  ⟨5781, .support (SupportBatch20.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok39 (by rfl) (by rfl))⟩,
  ⟨5782, .support (SupportBatch20.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok39 (by rfl) (by rfl))⟩,
  ⟨5783, .support (SupportBatch20.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok39 (by rfl) (by rfl))⟩,
  ⟨5784, .support (SupportBatch20.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok39 (by rfl) (by rfl))⟩,
  ⟨5786, .support (SupportBatch20.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok40 (by rfl) (by rfl))⟩,
  ⟨5787, .support (SupportBatch20.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok40 (by rfl) (by rfl))⟩,
  ⟨5788, .support (SupportBatch20.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok40 (by rfl) (by rfl))⟩,
  ⟨5793, .support (SupportBatch20.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok40 (by rfl) (by rfl))⟩,
  ⟨5794, .support (SupportBatch20.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok41 (by rfl) (by rfl))⟩,
  ⟨5795, .support (SupportBatch20.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok41 (by rfl) (by rfl))⟩,
  ⟨5796, .support (SupportBatch20.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok41 (by rfl) (by rfl))⟩,
  ⟨5798, .support (SupportBatch20.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok41 (by rfl) (by rfl))⟩,
  ⟨5800, .support (SupportBatch20.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok42 (by rfl) (by rfl))⟩,
  ⟨5801, .support (SupportBatch20.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok42 (by rfl) (by rfl))⟩,
  ⟨5802, .support (SupportBatch20.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok42 (by rfl) (by rfl))⟩,
  ⟨5803, .support (SupportBatch20.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok42 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block85.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block85.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes85
