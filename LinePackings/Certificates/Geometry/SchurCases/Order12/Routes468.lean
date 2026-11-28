module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block468
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch93

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes468
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨30220, .support (SupportBatch93.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok2 (by rfl) (by rfl))⟩,
  ⟨30221, .support (SupportBatch93.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch93.ok2 (by rfl) (by rfl))⟩,
  ⟨30222, .support (SupportBatch93.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok3 (by rfl) (by rfl))⟩,
  ⟨30225, .support (SupportBatch93.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok3 (by rfl) (by rfl))⟩,
  ⟨30227, .support (SupportBatch93.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok4 (by rfl) (by rfl))⟩,
  ⟨30228, .support (SupportBatch93.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch93.ok4 (by rfl) (by rfl))⟩,
  ⟨30229, .support (SupportBatch93.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok4 (by rfl) (by rfl))⟩,
  ⟨30230, .support (SupportBatch93.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch93.ok4 (by rfl) (by rfl))⟩,
  ⟨30232, .support (SupportBatch93.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok5 (by rfl) (by rfl))⟩,
  ⟨30238, .support (SupportBatch93.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok6 (by rfl) (by rfl))⟩,
  ⟨30239, .support (SupportBatch93.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch93.ok6 (by rfl) (by rfl))⟩,
  ⟨30241, .support (SupportBatch93.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok6 (by rfl) (by rfl))⟩,
  ⟨30247, .support (SupportBatch93.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok7 (by rfl) (by rfl))⟩,
  ⟨30248, .support (SupportBatch93.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch93.ok7 (by rfl) (by rfl))⟩,
  ⟨30262, .support (SupportBatch93.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch93.ok9 (by rfl) (by rfl))⟩,
  ⟨30266, .support (SupportBatch93.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok10 (by rfl) (by rfl))⟩,
  ⟨30268, .support (SupportBatch93.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch93.ok10 (by rfl) (by rfl))⟩,
  ⟨30274, .support (SupportBatch93.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok10 (by rfl) (by rfl))⟩,
  ⟨30275, .support (SupportBatch93.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch93.ok10 (by rfl) (by rfl))⟩,
  ⟨30276, .support (SupportBatch93.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok11 (by rfl) (by rfl))⟩,
  ⟨30278, .support (SupportBatch93.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch93.ok11 (by rfl) (by rfl))⟩,
  ⟨30279, .support (SupportBatch93.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok11 (by rfl) (by rfl))⟩,
  ⟨30281, .support (SupportBatch93.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch93.ok11 (by rfl) (by rfl))⟩,
  ⟨30282, .support (SupportBatch93.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok12 (by rfl) (by rfl))⟩,
  ⟨30283, .positive (stress1Chunk_sound StressBatch2.ok14 30283 (by decide))⟩,
  ⟨30284, .support (SupportBatch93.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch93.ok12 (by rfl) (by rfl))⟩,
  ⟨30285, .support (SupportBatch93.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok12 (by rfl) (by rfl))⟩,
  ⟨30286, .positive (stress1Chunk_sound StressBatch2.ok14 30286 (by decide))⟩,
  ⟨30288, .support (SupportBatch93.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch93.ok12 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block468.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block468.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes468
