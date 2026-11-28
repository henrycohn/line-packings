module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block303
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch62

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes303
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨17975, .support (SupportBatch62.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok34 (by rfl) (by rfl))⟩,
  ⟨17976, .support (SupportBatch62.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok34 (by rfl) (by rfl))⟩,
  ⟨17978, .support (SupportBatch62.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok35 (by rfl) (by rfl))⟩,
  ⟨17980, .support (SupportBatch62.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok35 (by rfl) (by rfl))⟩,
  ⟨17981, .support (SupportBatch62.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok35 (by rfl) (by rfl))⟩,
  ⟨17982, .support (SupportBatch62.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok36 (by rfl) (by rfl))⟩,
  ⟨17983, .support (SupportBatch62.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok36 (by rfl) (by rfl))⟩,
  ⟨17984, .support (SupportBatch62.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok36 (by rfl) (by rfl))⟩,
  ⟨17985, .support (SupportBatch62.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok36 (by rfl) (by rfl))⟩,
  ⟨17986, .support (SupportBatch62.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok37 (by rfl) (by rfl))⟩,
  ⟨17987, .support (SupportBatch62.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok37 (by rfl) (by rfl))⟩,
  ⟨17988, .support (SupportBatch62.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok37 (by rfl) (by rfl))⟩,
  ⟨17989, .support (SupportBatch62.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok37 (by rfl) (by rfl))⟩,
  ⟨17990, .support (SupportBatch62.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok38 (by rfl) (by rfl))⟩,
  ⟨17991, .support (SupportBatch62.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok38 (by rfl) (by rfl))⟩,
  ⟨17992, .support (SupportBatch62.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok38 (by rfl) (by rfl))⟩,
  ⟨17994, .support (SupportBatch62.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok38 (by rfl) (by rfl))⟩,
  ⟨17996, .support (SupportBatch62.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok39 (by rfl) (by rfl))⟩,
  ⟨17998, .support (SupportBatch62.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok39 (by rfl) (by rfl))⟩,
  ⟨17999, .support (SupportBatch62.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok39 (by rfl) (by rfl))⟩,
  ⟨18000, .support (SupportBatch62.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok39 (by rfl) (by rfl))⟩,
  ⟨18001, .support (SupportBatch62.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok40 (by rfl) (by rfl))⟩,
  ⟨18002, .support (SupportBatch62.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok40 (by rfl) (by rfl))⟩,
  ⟨18003, .support (SupportBatch62.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok40 (by rfl) (by rfl))⟩,
  ⟨18004, .support (SupportBatch62.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok40 (by rfl) (by rfl))⟩,
  ⟨18005, .support (SupportBatch62.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok41 (by rfl) (by rfl))⟩,
  ⟨18006, .support (SupportBatch62.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok41 (by rfl) (by rfl))⟩,
  ⟨18007, .support (SupportBatch62.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok41 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block303.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block303.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes303
