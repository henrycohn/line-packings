module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block273
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch57

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes273
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15799, .support (SupportBatch57.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok11 (by rfl) (by rfl))⟩,
  ⟨15800, .support (SupportBatch57.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok12 (by rfl) (by rfl))⟩,
  ⟨15803, .support (SupportBatch57.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok12 (by rfl) (by rfl))⟩,
  ⟨15806, .support (SupportBatch57.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok12 (by rfl) (by rfl))⟩,
  ⟨15807, .support (SupportBatch57.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok12 (by rfl) (by rfl))⟩,
  ⟨15808, .support (SupportBatch57.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok13 (by rfl) (by rfl))⟩,
  ⟨15809, .support (SupportBatch57.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok13 (by rfl) (by rfl))⟩,
  ⟨15810, .support (SupportBatch57.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok13 (by rfl) (by rfl))⟩,
  ⟨15811, .support (SupportBatch57.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok13 (by rfl) (by rfl))⟩,
  ⟨15812, .support (SupportBatch57.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok14 (by rfl) (by rfl))⟩,
  ⟨15814, .support (SupportBatch57.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok14 (by rfl) (by rfl))⟩,
  ⟨15815, .support (SupportBatch57.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok14 (by rfl) (by rfl))⟩,
  ⟨15818, .support (SupportBatch57.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok14 (by rfl) (by rfl))⟩,
  ⟨15819, .support (SupportBatch57.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok15 (by rfl) (by rfl))⟩,
  ⟨15821, .support (SupportBatch57.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok15 (by rfl) (by rfl))⟩,
  ⟨15826, .support (SupportBatch57.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok15 (by rfl) (by rfl))⟩,
  ⟨15827, .support (SupportBatch57.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok15 (by rfl) (by rfl))⟩,
  ⟨15829, .support (SupportBatch57.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok16 (by rfl) (by rfl))⟩,
  ⟨15831, .support (SupportBatch57.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok16 (by rfl) (by rfl))⟩,
  ⟨15838, .support (SupportBatch57.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok17 (by rfl) (by rfl))⟩,
  ⟨15840, .support (SupportBatch57.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok17 (by rfl) (by rfl))⟩,
  ⟨15843, .support (SupportBatch57.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok18 (by rfl) (by rfl))⟩,
  ⟨15845, .support (SupportBatch57.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok19 (by rfl) (by rfl))⟩,
  ⟨15847, .support (SupportBatch57.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok19 (by rfl) (by rfl))⟩,
  ⟨15848, .support (SupportBatch57.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok19 (by rfl) (by rfl))⟩,
  ⟨15849, .support (SupportBatch57.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok20 (by rfl) (by rfl))⟩,
  ⟨15850, .support (SupportBatch57.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok20 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block273.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block273.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes273
