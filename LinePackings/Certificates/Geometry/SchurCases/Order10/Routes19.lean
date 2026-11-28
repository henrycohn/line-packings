module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block19
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch2

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes19
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨1726, .support (SupportBatch2.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok11 (by rfl) (by rfl))⟩,
  ⟨1759, .support (SupportBatch2.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok11 (by rfl) (by rfl))⟩,
  ⟨1764, .support (SupportBatch2.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok12 (by rfl) (by rfl))⟩,
  ⟨1766, .support (SupportBatch2.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok12 (by rfl) (by rfl))⟩,
  ⟨1767, .support (SupportBatch2.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok12 (by rfl) (by rfl))⟩,
  ⟨1778, .support (SupportBatch2.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok12 (by rfl) (by rfl))⟩,
  ⟨1780, .support (SupportBatch2.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok13 (by rfl) (by rfl))⟩,
  ⟨1797, .support (SupportBatch2.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok13 (by rfl) (by rfl))⟩,
  ⟨1800, .support (SupportBatch2.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok13 (by rfl) (by rfl))⟩,
  ⟨1815, .support (SupportBatch2.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok13 (by rfl) (by rfl))⟩,
  ⟨1816, .support (SupportBatch2.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok14 (by rfl) (by rfl))⟩,
  ⟨1818, .support (SupportBatch2.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok14 (by rfl) (by rfl))⟩,
  ⟨1821, .support (SupportBatch2.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok14 (by rfl) (by rfl))⟩,
  ⟨1823, .support (SupportBatch2.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok14 (by rfl) (by rfl))⟩,
  ⟨1824, .support (SupportBatch2.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok15 (by rfl) (by rfl))⟩,
  ⟨1828, .support (SupportBatch2.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok15 (by rfl) (by rfl))⟩,
  ⟨1829, .support (SupportBatch2.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok15 (by rfl) (by rfl))⟩,
  ⟨1834, .support (SupportBatch2.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok15 (by rfl) (by rfl))⟩,
  ⟨1835, .support (SupportBatch2.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok16 (by rfl) (by rfl))⟩,
  ⟨1837, .support (SupportBatch2.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok16 (by rfl) (by rfl))⟩,
  ⟨1839, .support (SupportBatch2.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok16 (by rfl) (by rfl))⟩,
  ⟨1840, .support (SupportBatch2.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok16 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block19.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block19.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes19
