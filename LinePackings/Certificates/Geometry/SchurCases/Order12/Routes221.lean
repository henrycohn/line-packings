module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block221
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch47

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes221
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12733, .support (SupportBatch47.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok9 (by rfl) (by rfl))⟩,
  ⟨12735, .support (SupportBatch47.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok9 (by rfl) (by rfl))⟩,
  ⟨12736, .support (SupportBatch47.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok9 (by rfl) (by rfl))⟩,
  ⟨12738, .support (SupportBatch47.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok9 (by rfl) (by rfl))⟩,
  ⟨12739, .support (SupportBatch47.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok10 (by rfl) (by rfl))⟩,
  ⟨12740, .support (SupportBatch47.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok10 (by rfl) (by rfl))⟩,
  ⟨12742, .support (SupportBatch47.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok10 (by rfl) (by rfl))⟩,
  ⟨12744, .support (SupportBatch47.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok10 (by rfl) (by rfl))⟩,
  ⟨12748, .support (SupportBatch47.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok11 (by rfl) (by rfl))⟩,
  ⟨12750, .support (SupportBatch47.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok11 (by rfl) (by rfl))⟩,
  ⟨12751, .support (SupportBatch47.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok11 (by rfl) (by rfl))⟩,
  ⟨12752, .support (SupportBatch47.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok11 (by rfl) (by rfl))⟩,
  ⟨12753, .support (SupportBatch47.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok12 (by rfl) (by rfl))⟩,
  ⟨12754, .support (SupportBatch47.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok12 (by rfl) (by rfl))⟩,
  ⟨12756, .support (SupportBatch47.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok12 (by rfl) (by rfl))⟩,
  ⟨12757, .support (SupportBatch47.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok12 (by rfl) (by rfl))⟩,
  ⟨12758, .support (SupportBatch47.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok13 (by rfl) (by rfl))⟩,
  ⟨12759, .support (SupportBatch47.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok13 (by rfl) (by rfl))⟩,
  ⟨12760, .support (SupportBatch47.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok13 (by rfl) (by rfl))⟩,
  ⟨12761, .support (SupportBatch47.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok13 (by rfl) (by rfl))⟩,
  ⟨12762, .support (SupportBatch47.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok14 (by rfl) (by rfl))⟩,
  ⟨12763, .support (SupportBatch47.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok14 (by rfl) (by rfl))⟩,
  ⟨12765, .support (SupportBatch47.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok14 (by rfl) (by rfl))⟩,
  ⟨12766, .support (SupportBatch47.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok14 (by rfl) (by rfl))⟩,
  ⟨12767, .support (SupportBatch47.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok15 (by rfl) (by rfl))⟩,
  ⟨12770, .support (SupportBatch47.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok15 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block221.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block221.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes221
