module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block458
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch90

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes458
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨27837, .support (SupportBatch90.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch90.ok22 (by rfl) (by rfl))⟩,
  ⟨27838, .support (SupportBatch90.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch90.ok22 (by rfl) (by rfl))⟩,
  ⟨27839, .support (SupportBatch90.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch90.ok22 (by rfl) (by rfl))⟩,
  ⟨27840, .support (SupportBatch90.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch90.ok23 (by rfl) (by rfl))⟩,
  ⟨27841, .support (SupportBatch90.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch90.ok23 (by rfl) (by rfl))⟩,
  ⟨27850, .support (SupportBatch90.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch90.ok24 (by rfl) (by rfl))⟩,
  ⟨27854, .support (SupportBatch90.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch90.ok24 (by rfl) (by rfl))⟩,
  ⟨27857, .support (SupportBatch90.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch90.ok24 (by rfl) (by rfl))⟩,
  ⟨27858, .support (SupportBatch90.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch90.ok24 (by rfl) (by rfl))⟩,
  ⟨27862, .support (SupportBatch90.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch90.ok25 (by rfl) (by rfl))⟩,
  ⟨27888, .support (SupportBatch90.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch90.ok26 (by rfl) (by rfl))⟩,
  ⟨27894, .support (SupportBatch90.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch90.ok26 (by rfl) (by rfl))⟩,
  ⟨27896, .support (SupportBatch90.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch90.ok26 (by rfl) (by rfl))⟩,
  ⟨27914, .support (SupportBatch90.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch90.ok26 (by rfl) (by rfl))⟩,
  ⟨27965, .support (SupportBatch90.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch90.ok33 (by rfl) (by rfl))⟩,
  ⟨27966, .support (SupportBatch90.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch90.ok34 (by rfl) (by rfl))⟩,
  ⟨27977, .support (SupportBatch90.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch90.ok35 (by rfl) (by rfl))⟩,
  ⟨27981, .support (SupportBatch90.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch90.ok35 (by rfl) (by rfl))⟩,
  ⟨27990, .support (SupportBatch90.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch90.ok36 (by rfl) (by rfl))⟩,
  ⟨27992, .support (SupportBatch90.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch90.ok36 (by rfl) (by rfl))⟩,
  ⟨28014, .support (SupportBatch90.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch90.ok37 (by rfl) (by rfl))⟩,
  ⟨28048, .support (SupportBatch90.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch90.ok38 (by rfl) (by rfl))⟩,
  ⟨28050, .support (SupportBatch90.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch90.ok38 (by rfl) (by rfl))⟩,
  ⟨28051, .support (SupportBatch90.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch90.ok38 (by rfl) (by rfl))⟩,
  ⟨28054, .support (SupportBatch90.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch90.ok39 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block458.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block458.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes458
