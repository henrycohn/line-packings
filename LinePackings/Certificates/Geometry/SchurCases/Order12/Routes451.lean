module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block451
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch88
public import LinePackings.Certificates.Cases.Order12.SupportBatch89

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes451
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨27276, .support (SupportBatch88.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok42 (by rfl) (by rfl))⟩,
  ⟨27278, .support (SupportBatch88.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok42 (by rfl) (by rfl))⟩,
  ⟨27279, .support (SupportBatch88.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok42 (by rfl) (by rfl))⟩,
  ⟨27280, .support (SupportBatch88.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok43 (by rfl) (by rfl))⟩,
  ⟨27281, .support (SupportBatch88.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok43 (by rfl) (by rfl))⟩,
  ⟨27283, .support (SupportBatch88.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok43 (by rfl) (by rfl))⟩,
  ⟨27284, .support (SupportBatch88.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok43 (by rfl) (by rfl))⟩,
  ⟨27286, .support (SupportBatch88.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok44 (by rfl) (by rfl))⟩,
  ⟨27290, .support (SupportBatch88.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok44 (by rfl) (by rfl))⟩,
  ⟨27295, .support (SupportBatch88.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok44 (by rfl) (by rfl))⟩,
  ⟨27297, .support (SupportBatch88.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok44 (by rfl) (by rfl))⟩,
  ⟨27300, .support (SupportBatch88.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok45 (by rfl) (by rfl))⟩,
  ⟨27312, .support (SupportBatch89.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch89.ok0 (by rfl) (by rfl))⟩,
  ⟨27315, .support (SupportBatch89.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch89.ok0 (by rfl) (by rfl))⟩,
  ⟨27316, .support (SupportBatch89.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch89.ok0 (by rfl) (by rfl))⟩,
  ⟨27318, .support (SupportBatch89.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok0 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block451.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block451.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes451
