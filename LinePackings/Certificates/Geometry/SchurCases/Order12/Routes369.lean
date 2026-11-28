module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block369
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch73

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes369
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨20277, .support (SupportBatch73.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok9 (by rfl) (by rfl))⟩,
  ⟨20279, .support (SupportBatch73.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok9 (by rfl) (by rfl))⟩,
  ⟨20280, .support (SupportBatch73.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok9 (by rfl) (by rfl))⟩,
  ⟨20282, .support (SupportBatch73.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok10 (by rfl) (by rfl))⟩,
  ⟨20284, .support (SupportBatch73.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok10 (by rfl) (by rfl))⟩,
  ⟨20285, .support (SupportBatch73.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok10 (by rfl) (by rfl))⟩,
  ⟨20286, .support (SupportBatch73.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok10 (by rfl) (by rfl))⟩,
  ⟨20287, .support (SupportBatch73.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok11 (by rfl) (by rfl))⟩,
  ⟨20288, .support (SupportBatch73.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok11 (by rfl) (by rfl))⟩,
  ⟨20289, .support (SupportBatch73.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok11 (by rfl) (by rfl))⟩,
  ⟨20291, .support (SupportBatch73.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok11 (by rfl) (by rfl))⟩,
  ⟨20292, .support (SupportBatch73.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok12 (by rfl) (by rfl))⟩,
  ⟨20293, .support (SupportBatch73.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok12 (by rfl) (by rfl))⟩,
  ⟨20294, .support (SupportBatch73.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok12 (by rfl) (by rfl))⟩,
  ⟨20303, .support (SupportBatch73.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok12 (by rfl) (by rfl))⟩,
  ⟨20304, .support (SupportBatch73.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok13 (by rfl) (by rfl))⟩,
  ⟨20306, .support (SupportBatch73.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok13 (by rfl) (by rfl))⟩,
  ⟨20308, .support (SupportBatch73.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok13 (by rfl) (by rfl))⟩,
  ⟨20309, .support (SupportBatch73.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok13 (by rfl) (by rfl))⟩,
  ⟨20311, .support (SupportBatch73.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok14 (by rfl) (by rfl))⟩,
  ⟨20312, .support (SupportBatch73.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok14 (by rfl) (by rfl))⟩,
  ⟨20314, .support (SupportBatch73.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok14 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block369.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block369.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes369
