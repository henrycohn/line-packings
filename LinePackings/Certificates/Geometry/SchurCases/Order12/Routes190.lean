module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block190
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch41

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes190
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11280, .support (SupportBatch41.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok7 (by rfl) (by rfl))⟩,
  ⟨11281, .support (SupportBatch41.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok8 (by rfl) (by rfl))⟩,
  ⟨11282, .support (SupportBatch41.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok8 (by rfl) (by rfl))⟩,
  ⟨11283, .support (SupportBatch41.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok8 (by rfl) (by rfl))⟩,
  ⟨11284, .support (SupportBatch41.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok8 (by rfl) (by rfl))⟩,
  ⟨11285, .support (SupportBatch41.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok9 (by rfl) (by rfl))⟩,
  ⟨11286, .support (SupportBatch41.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok9 (by rfl) (by rfl))⟩,
  ⟨11287, .support (SupportBatch41.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok9 (by rfl) (by rfl))⟩,
  ⟨11288, .support (SupportBatch41.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok9 (by rfl) (by rfl))⟩,
  ⟨11291, .support (SupportBatch41.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok10 (by rfl) (by rfl))⟩,
  ⟨11292, .support (SupportBatch41.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok10 (by rfl) (by rfl))⟩,
  ⟨11293, .support (SupportBatch41.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok10 (by rfl) (by rfl))⟩,
  ⟨11294, .support (SupportBatch41.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok10 (by rfl) (by rfl))⟩,
  ⟨11298, .support (SupportBatch41.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok11 (by rfl) (by rfl))⟩,
  ⟨11300, .support (SupportBatch41.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok11 (by rfl) (by rfl))⟩,
  ⟨11301, .support (SupportBatch41.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok12 (by rfl) (by rfl))⟩,
  ⟨11304, .support (SupportBatch41.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok12 (by rfl) (by rfl))⟩,
  ⟨11305, .support (SupportBatch41.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok13 (by rfl) (by rfl))⟩,
  ⟨11306, .support (SupportBatch41.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok13 (by rfl) (by rfl))⟩,
  ⟨11307, .support (SupportBatch41.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok13 (by rfl) (by rfl))⟩,
  ⟨11308, .support (SupportBatch41.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok13 (by rfl) (by rfl))⟩,
  ⟨11310, .support (SupportBatch41.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok14 (by rfl) (by rfl))⟩,
  ⟨11312, .support (SupportBatch41.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok14 (by rfl) (by rfl))⟩,
  ⟨11313, .support (SupportBatch41.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok14 (by rfl) (by rfl))⟩,
  ⟨11314, .support (SupportBatch41.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok14 (by rfl) (by rfl))⟩,
  ⟨11315, .support (SupportBatch41.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok15 (by rfl) (by rfl))⟩,
  ⟨11316, .support (SupportBatch41.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok15 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block190.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block190.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes190
