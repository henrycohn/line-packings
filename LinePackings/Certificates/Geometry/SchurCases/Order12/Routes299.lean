module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block299
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch62

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes299
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨17791, .support (SupportBatch62.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok7 (by rfl) (by rfl))⟩,
  ⟨17794, .support (SupportBatch62.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok7 (by rfl) (by rfl))⟩,
  ⟨17797, .support (SupportBatch62.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok7 (by rfl) (by rfl))⟩,
  ⟨17799, .support (SupportBatch62.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok8 (by rfl) (by rfl))⟩,
  ⟨17800, .support (SupportBatch62.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok8 (by rfl) (by rfl))⟩,
  ⟨17804, .support (SupportBatch62.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok8 (by rfl) (by rfl))⟩,
  ⟨17807, .support (SupportBatch62.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok8 (by rfl) (by rfl))⟩,
  ⟨17810, .support (SupportBatch62.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok9 (by rfl) (by rfl))⟩,
  ⟨17812, .support (SupportBatch62.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok9 (by rfl) (by rfl))⟩,
  ⟨17814, .support (SupportBatch62.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok9 (by rfl) (by rfl))⟩,
  ⟨17816, .support (SupportBatch62.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok9 (by rfl) (by rfl))⟩,
  ⟨17818, .support (SupportBatch62.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok10 (by rfl) (by rfl))⟩,
  ⟨17824, .support (SupportBatch62.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok10 (by rfl) (by rfl))⟩,
  ⟨17825, .support (SupportBatch62.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok10 (by rfl) (by rfl))⟩,
  ⟨17829, .support (SupportBatch62.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok10 (by rfl) (by rfl))⟩,
  ⟨17832, .support (SupportBatch62.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok11 (by rfl) (by rfl))⟩,
  ⟨17834, .support (SupportBatch62.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok11 (by rfl) (by rfl))⟩,
  ⟨17840, .support (SupportBatch62.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok11 (by rfl) (by rfl))⟩,
  ⟨17841, .support (SupportBatch62.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok11 (by rfl) (by rfl))⟩,
  ⟨17845, .support (SupportBatch62.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok12 (by rfl) (by rfl))⟩,
  ⟨17847, .support (SupportBatch62.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok12 (by rfl) (by rfl))⟩,
  ⟨17848, .support (SupportBatch62.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok12 (by rfl) (by rfl))⟩,
  ⟨17849, .support (SupportBatch62.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok12 (by rfl) (by rfl))⟩,
  ⟨17850, .support (SupportBatch62.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok13 (by rfl) (by rfl))⟩,
  ⟨17851, .support (SupportBatch62.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok13 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block299.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block299.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes299
