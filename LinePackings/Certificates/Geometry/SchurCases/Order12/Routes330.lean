module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block330
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch67

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes330
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18803, .support (SupportBatch67.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok0 (by rfl) (by rfl))⟩,
  ⟨18805, .support (SupportBatch67.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok0 (by rfl) (by rfl))⟩,
  ⟨18806, .support (SupportBatch67.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok0 (by rfl) (by rfl))⟩,
  ⟨18807, .support (SupportBatch67.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok0 (by rfl) (by rfl))⟩,
  ⟨18809, .support (SupportBatch67.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok1 (by rfl) (by rfl))⟩,
  ⟨18810, .support (SupportBatch67.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok1 (by rfl) (by rfl))⟩,
  ⟨18811, .support (SupportBatch67.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok1 (by rfl) (by rfl))⟩,
  ⟨18812, .support (SupportBatch67.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok2 (by rfl) (by rfl))⟩,
  ⟨18813, .support (SupportBatch67.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok2 (by rfl) (by rfl))⟩,
  ⟨18814, .support (SupportBatch67.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok2 (by rfl) (by rfl))⟩,
  ⟨18815, .support (SupportBatch67.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok2 (by rfl) (by rfl))⟩,
  ⟨18816, .support (SupportBatch67.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok3 (by rfl) (by rfl))⟩,
  ⟨18817, .support (SupportBatch67.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok3 (by rfl) (by rfl))⟩,
  ⟨18819, .support (SupportBatch67.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok3 (by rfl) (by rfl))⟩,
  ⟨18820, .support (SupportBatch67.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok3 (by rfl) (by rfl))⟩,
  ⟨18822, .support (SupportBatch67.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok4 (by rfl) (by rfl))⟩,
  ⟨18825, .support (SupportBatch67.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok4 (by rfl) (by rfl))⟩,
  ⟨18826, .support (SupportBatch67.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok4 (by rfl) (by rfl))⟩,
  ⟨18828, .support (SupportBatch67.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok4 (by rfl) (by rfl))⟩,
  ⟨18829, .support (SupportBatch67.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok5 (by rfl) (by rfl))⟩,
  ⟨18831, .support (SupportBatch67.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok5 (by rfl) (by rfl))⟩,
  ⟨18832, .support (SupportBatch67.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok5 (by rfl) (by rfl))⟩,
  ⟨18833, .support (SupportBatch67.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok5 (by rfl) (by rfl))⟩,
  ⟨18834, .support (SupportBatch67.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok6 (by rfl) (by rfl))⟩,
  ⟨18835, .support (SupportBatch67.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok6 (by rfl) (by rfl))⟩,
  ⟨18836, .support (SupportBatch67.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok6 (by rfl) (by rfl))⟩,
  ⟨18841, .support (SupportBatch67.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok7 (by rfl) (by rfl))⟩,
  ⟨18842, .support (SupportBatch67.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok8 (by rfl) (by rfl))⟩,
  ⟨18843, .support (SupportBatch67.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok8 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block330.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block330.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes330
