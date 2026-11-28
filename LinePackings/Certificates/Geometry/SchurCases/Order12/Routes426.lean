module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block426
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch83
public import LinePackings.Certificates.Cases.Order12.SupportBatch84

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes426
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨24578, .support (SupportBatch83.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok30 (by rfl) (by rfl))⟩,
  ⟨24586, .support (SupportBatch83.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok31 (by rfl) (by rfl))⟩,
  ⟨24595, .support (SupportBatch83.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok31 (by rfl) (by rfl))⟩,
  ⟨24635, .support (SupportBatch83.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok33 (by rfl) (by rfl))⟩,
  ⟨24639, .support (SupportBatch83.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok34 (by rfl) (by rfl))⟩,
  ⟨24649, .support (SupportBatch83.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok34 (by rfl) (by rfl))⟩,
  ⟨24671, .support (SupportBatch83.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok35 (by rfl) (by rfl))⟩,
  ⟨24673, .support (SupportBatch83.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok35 (by rfl) (by rfl))⟩,
  ⟨24674, .support (SupportBatch83.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok35 (by rfl) (by rfl))⟩,
  ⟨24677, .support (SupportBatch83.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok35 (by rfl) (by rfl))⟩,
  ⟨24681, .support (SupportBatch83.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok36 (by rfl) (by rfl))⟩,
  ⟨24713, .support (SupportBatch83.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok36 (by rfl) (by rfl))⟩,
  ⟨24740, .support (SupportBatch83.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok36 (by rfl) (by rfl))⟩,
  ⟨24741, .support (SupportBatch83.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok36 (by rfl) (by rfl))⟩,
  ⟨24749, .support (SupportBatch83.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok37 (by rfl) (by rfl))⟩,
  ⟨24750, .support (SupportBatch83.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok37 (by rfl) (by rfl))⟩,
  ⟨24765, .support (SupportBatch83.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok37 (by rfl) (by rfl))⟩,
  ⟨24804, .support (SupportBatch83.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok38 (by rfl) (by rfl))⟩,
  ⟨24805, .support (SupportBatch83.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok38 (by rfl) (by rfl))⟩,
  ⟨24832, .support (SupportBatch83.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok39 (by rfl) (by rfl))⟩,
  ⟨24841, .support (SupportBatch83.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok39 (by rfl) (by rfl))⟩,
  ⟨24850, .support (SupportBatch83.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok39 (by rfl) (by rfl))⟩,
  ⟨24869, .support (SupportBatch83.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok39 (by rfl) (by rfl))⟩,
  ⟨24871, .support (SupportBatch83.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok40 (by rfl) (by rfl))⟩,
  ⟨24872, .support (SupportBatch84.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok0 (by rfl) (by rfl))⟩,
  ⟨24873, .support (SupportBatch84.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok0 (by rfl) (by rfl))⟩,
  ⟨24874, .support (SupportBatch84.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok0 (by rfl) (by rfl))⟩,
  ⟨24877, .support (SupportBatch84.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok0 (by rfl) (by rfl))⟩,
  ⟨24888, .support (SupportBatch84.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok1 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block426.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block426.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes426
