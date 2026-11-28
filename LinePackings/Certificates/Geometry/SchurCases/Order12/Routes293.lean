module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block293
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch61

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes293
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨17446, .support (SupportBatch61.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok2 (by rfl) (by rfl))⟩,
  ⟨17449, .support (SupportBatch61.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok2 (by rfl) (by rfl))⟩,
  ⟨17450, .support (SupportBatch61.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok3 (by rfl) (by rfl))⟩,
  ⟨17451, .support (SupportBatch61.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok3 (by rfl) (by rfl))⟩,
  ⟨17452, .support (SupportBatch61.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok3 (by rfl) (by rfl))⟩,
  ⟨17453, .support (SupportBatch61.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok3 (by rfl) (by rfl))⟩,
  ⟨17454, .support (SupportBatch61.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok4 (by rfl) (by rfl))⟩,
  ⟨17455, .support (SupportBatch61.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok4 (by rfl) (by rfl))⟩,
  ⟨17456, .support (SupportBatch61.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok4 (by rfl) (by rfl))⟩,
  ⟨17475, .support (SupportBatch61.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok6 (by rfl) (by rfl))⟩,
  ⟨17486, .support (SupportBatch61.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok7 (by rfl) (by rfl))⟩,
  ⟨17491, .support (SupportBatch61.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok8 (by rfl) (by rfl))⟩,
  ⟨17497, .support (SupportBatch61.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok8 (by rfl) (by rfl))⟩,
  ⟨17505, .support (SupportBatch61.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok10 (by rfl) (by rfl))⟩,
  ⟨17506, .support (SupportBatch61.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok10 (by rfl) (by rfl))⟩,
  ⟨17508, .support (SupportBatch61.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok10 (by rfl) (by rfl))⟩,
  ⟨17509, .support (SupportBatch61.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok10 (by rfl) (by rfl))⟩,
  ⟨17510, .support (SupportBatch61.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok11 (by rfl) (by rfl))⟩,
  ⟨17511, .support (SupportBatch61.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok11 (by rfl) (by rfl))⟩,
  ⟨17512, .support (SupportBatch61.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok11 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block293.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block293.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes293
