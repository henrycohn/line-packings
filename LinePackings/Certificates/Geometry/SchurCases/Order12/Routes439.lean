module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block439
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch86

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes439
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨26476, .support (SupportBatch86.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok34 (by rfl) (by rfl))⟩,
  ⟨26477, .support (SupportBatch86.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok35 (by rfl) (by rfl))⟩,
  ⟨26479, .support (SupportBatch86.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok35 (by rfl) (by rfl))⟩,
  ⟨26480, .support (SupportBatch86.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok35 (by rfl) (by rfl))⟩,
  ⟨26485, .support (SupportBatch86.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok35 (by rfl) (by rfl))⟩,
  ⟨26486, .support (SupportBatch86.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok36 (by rfl) (by rfl))⟩,
  ⟨26487, .support (SupportBatch86.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok36 (by rfl) (by rfl))⟩,
  ⟨26488, .support (SupportBatch86.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok36 (by rfl) (by rfl))⟩,
  ⟨26489, .support (SupportBatch86.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok36 (by rfl) (by rfl))⟩,
  ⟨26492, .support (SupportBatch86.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok37 (by rfl) (by rfl))⟩,
  ⟨26493, .support (SupportBatch86.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok37 (by rfl) (by rfl))⟩,
  ⟨26496, .support (SupportBatch86.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok37 (by rfl) (by rfl))⟩,
  ⟨26497, .support (SupportBatch86.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok37 (by rfl) (by rfl))⟩,
  ⟨26499, .support (SupportBatch86.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok38 (by rfl) (by rfl))⟩,
  ⟨26502, .support (SupportBatch86.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok38 (by rfl) (by rfl))⟩,
  ⟨26504, .support (SupportBatch86.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok38 (by rfl) (by rfl))⟩,
  ⟨26510, .support (SupportBatch86.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok38 (by rfl) (by rfl))⟩,
  ⟨26518, .support (SupportBatch86.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok39 (by rfl) (by rfl))⟩,
  ⟨26520, .support (SupportBatch86.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok39 (by rfl) (by rfl))⟩,
  ⟨26523, .support (SupportBatch86.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok39 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block439.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block439.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes439
