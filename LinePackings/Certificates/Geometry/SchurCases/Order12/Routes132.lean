module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block132
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch31

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes132
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨8809, .support (SupportBatch31.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok16 (by rfl) (by rfl))⟩,
  ⟨8810, .support (SupportBatch31.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok16 (by rfl) (by rfl))⟩,
  ⟨8811, .support (SupportBatch31.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok16 (by rfl) (by rfl))⟩,
  ⟨8813, .support (SupportBatch31.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok16 (by rfl) (by rfl))⟩,
  ⟨8814, .support (SupportBatch31.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok17 (by rfl) (by rfl))⟩,
  ⟨8815, .support (SupportBatch31.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok17 (by rfl) (by rfl))⟩,
  ⟨8816, .support (SupportBatch31.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok17 (by rfl) (by rfl))⟩,
  ⟨8817, .support (SupportBatch31.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok17 (by rfl) (by rfl))⟩,
  ⟨8818, .support (SupportBatch31.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok18 (by rfl) (by rfl))⟩,
  ⟨8819, .support (SupportBatch31.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok18 (by rfl) (by rfl))⟩,
  ⟨8820, .support (SupportBatch31.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok18 (by rfl) (by rfl))⟩,
  ⟨8821, .support (SupportBatch31.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok18 (by rfl) (by rfl))⟩,
  ⟨8822, .support (SupportBatch31.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok19 (by rfl) (by rfl))⟩,
  ⟨8823, .positive (stress1Chunk_sound StressBatch2.ok5 8823 (by decide))⟩,
  ⟨8824, .positive (stress1Chunk_sound StressBatch2.ok5 8824 (by decide))⟩,
  ⟨8825, .support (SupportBatch31.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok19 (by rfl) (by rfl))⟩,
  ⟨8826, .support (SupportBatch31.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok19 (by rfl) (by rfl))⟩,
  ⟨8827, .support (SupportBatch31.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok19 (by rfl) (by rfl))⟩,
  ⟨8828, .support (SupportBatch31.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok20 (by rfl) (by rfl))⟩,
  ⟨8829, .support (SupportBatch31.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok20 (by rfl) (by rfl))⟩,
  ⟨8830, .positive (stress1Chunk_sound StressBatch2.ok5 8830 (by decide))⟩,
  ⟨8831, .support (SupportBatch31.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok20 (by rfl) (by rfl))⟩,
  ⟨8832, .support (SupportBatch31.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok20 (by rfl) (by rfl))⟩,
  ⟨8833, .support (SupportBatch31.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok21 (by rfl) (by rfl))⟩,
  ⟨8834, .support (SupportBatch31.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok21 (by rfl) (by rfl))⟩,
  ⟨8835, .support (SupportBatch31.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok21 (by rfl) (by rfl))⟩,
  ⟨8836, .support (SupportBatch31.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok21 (by rfl) (by rfl))⟩,
  ⟨8837, .support (SupportBatch31.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok22 (by rfl) (by rfl))⟩,
  ⟨8838, .support (SupportBatch31.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok22 (by rfl) (by rfl))⟩,
  ⟨8839, .support (SupportBatch31.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok22 (by rfl) (by rfl))⟩,
  ⟨8840, .support (SupportBatch31.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok22 (by rfl) (by rfl))⟩,
  ⟨8841, .support (SupportBatch31.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok23 (by rfl) (by rfl))⟩,
  ⟨8842, .support (SupportBatch31.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok23 (by rfl) (by rfl))⟩,
  ⟨8843, .support (SupportBatch31.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok23 (by rfl) (by rfl))⟩,
  ⟨8845, .support (SupportBatch31.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok23 (by rfl) (by rfl))⟩,
  ⟨8846, .support (SupportBatch31.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok24 (by rfl) (by rfl))⟩,
  ⟨8847, .support (SupportBatch31.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok24 (by rfl) (by rfl))⟩,
  ⟨8848, .support (SupportBatch31.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok24 (by rfl) (by rfl))⟩,
  ⟨8849, .support (SupportBatch31.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok24 (by rfl) (by rfl))⟩,
  ⟨8859, .support (SupportBatch31.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok25 (by rfl) (by rfl))⟩,
  ⟨8860, .support (SupportBatch31.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok25 (by rfl) (by rfl))⟩,
  ⟨8861, .positive (stress1Chunk_sound StressBatch2.ok5 8861 (by decide))⟩,
  ⟨8862, .support (SupportBatch31.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok25 (by rfl) (by rfl))⟩,
  ⟨8863, .support (SupportBatch31.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok25 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block132.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block132.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes132
