module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block440
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch86
public import LinePackings.Certificates.Cases.Order12.SupportBatch87

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes440
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨26526, .support (SupportBatch86.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok39 (by rfl) (by rfl))⟩,
  ⟨26527, .support (SupportBatch86.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok40 (by rfl) (by rfl))⟩,
  ⟨26528, .support (SupportBatch86.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok40 (by rfl) (by rfl))⟩,
  ⟨26529, .support (SupportBatch86.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok40 (by rfl) (by rfl))⟩,
  ⟨26533, .support (SupportBatch86.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok40 (by rfl) (by rfl))⟩,
  ⟨26534, .support (SupportBatch87.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok0 (by rfl) (by rfl))⟩,
  ⟨26535, .support (SupportBatch87.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok0 (by rfl) (by rfl))⟩,
  ⟨26536, .support (SupportBatch87.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok0 (by rfl) (by rfl))⟩,
  ⟨26538, .support (SupportBatch87.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok0 (by rfl) (by rfl))⟩,
  ⟨26550, .support (SupportBatch87.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok1 (by rfl) (by rfl))⟩,
  ⟨26553, .support (SupportBatch87.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok1 (by rfl) (by rfl))⟩,
  ⟨26559, .support (SupportBatch87.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok1 (by rfl) (by rfl))⟩,
  ⟨26565, .support (SupportBatch87.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok1 (by rfl) (by rfl))⟩,
  ⟨26568, .support (SupportBatch87.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok2 (by rfl) (by rfl))⟩,
  ⟨26586, .support (SupportBatch87.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok2 (by rfl) (by rfl))⟩,
  ⟨26587, .support (SupportBatch87.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok2 (by rfl) (by rfl))⟩,
  ⟨26588, .support (SupportBatch87.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok2 (by rfl) (by rfl))⟩,
  ⟨26590, .support (SupportBatch87.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok3 (by rfl) (by rfl))⟩,
  ⟨26591, .support (SupportBatch87.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok3 (by rfl) (by rfl))⟩,
  ⟨26597, .support (SupportBatch87.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok3 (by rfl) (by rfl))⟩,
  ⟨26603, .support (SupportBatch87.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok3 (by rfl) (by rfl))⟩,
  ⟨26606, .support (SupportBatch87.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok4 (by rfl) (by rfl))⟩,
  ⟨26607, .support (SupportBatch87.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok4 (by rfl) (by rfl))⟩,
  ⟨26608, .support (SupportBatch87.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok4 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block440.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block440.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes440
