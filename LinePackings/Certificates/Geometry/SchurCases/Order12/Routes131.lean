module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block131
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch31

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes131
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨8773, .support (SupportBatch31.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok8 (by rfl) (by rfl))⟩,
  ⟨8774, .support (SupportBatch31.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok8 (by rfl) (by rfl))⟩,
  ⟨8775, .support (SupportBatch31.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok8 (by rfl) (by rfl))⟩,
  ⟨8776, .positive (stress1Chunk_sound StressBatch2.ok5 8776 (by decide))⟩,
  ⟨8777, .support (SupportBatch31.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok8 (by rfl) (by rfl))⟩,
  ⟨8778, .support (SupportBatch31.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok9 (by rfl) (by rfl))⟩,
  ⟨8779, .support (SupportBatch31.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok9 (by rfl) (by rfl))⟩,
  ⟨8780, .support (SupportBatch31.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok9 (by rfl) (by rfl))⟩,
  ⟨8781, .support (SupportBatch31.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok9 (by rfl) (by rfl))⟩,
  ⟨8782, .support (SupportBatch31.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok10 (by rfl) (by rfl))⟩,
  ⟨8783, .support (SupportBatch31.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok10 (by rfl) (by rfl))⟩,
  ⟨8784, .support (SupportBatch31.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok10 (by rfl) (by rfl))⟩,
  ⟨8785, .support (SupportBatch31.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok10 (by rfl) (by rfl))⟩,
  ⟨8786, .support (SupportBatch31.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok11 (by rfl) (by rfl))⟩,
  ⟨8787, .positive (stress1Chunk_sound StressBatch2.ok5 8787 (by decide))⟩,
  ⟨8788, .support (SupportBatch31.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok11 (by rfl) (by rfl))⟩,
  ⟨8789, .support (SupportBatch31.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok11 (by rfl) (by rfl))⟩,
  ⟨8790, .support (SupportBatch31.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok11 (by rfl) (by rfl))⟩,
  ⟨8791, .support (SupportBatch31.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok12 (by rfl) (by rfl))⟩,
  ⟨8792, .support (SupportBatch31.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok12 (by rfl) (by rfl))⟩,
  ⟨8794, .support (SupportBatch31.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok12 (by rfl) (by rfl))⟩,
  ⟨8795, .support (SupportBatch31.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok12 (by rfl) (by rfl))⟩,
  ⟨8796, .support (SupportBatch31.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok13 (by rfl) (by rfl))⟩,
  ⟨8797, .support (SupportBatch31.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok13 (by rfl) (by rfl))⟩,
  ⟨8798, .support (SupportBatch31.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok13 (by rfl) (by rfl))⟩,
  ⟨8799, .support (SupportBatch31.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok13 (by rfl) (by rfl))⟩,
  ⟨8801, .support (SupportBatch31.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok14 (by rfl) (by rfl))⟩,
  ⟨8802, .support (SupportBatch31.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok14 (by rfl) (by rfl))⟩,
  ⟨8803, .support (SupportBatch31.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok14 (by rfl) (by rfl))⟩,
  ⟨8804, .support (SupportBatch31.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok14 (by rfl) (by rfl))⟩,
  ⟨8805, .support (SupportBatch31.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok15 (by rfl) (by rfl))⟩,
  ⟨8806, .support (SupportBatch31.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok15 (by rfl) (by rfl))⟩,
  ⟨8807, .support (SupportBatch31.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok15 (by rfl) (by rfl))⟩,
  ⟨8808, .support (SupportBatch31.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok15 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block131.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block131.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes131
