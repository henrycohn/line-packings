module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block11
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch3

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes11
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨875, .support (SupportBatch3.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok14 (by rfl) (by rfl))⟩,
  ⟨876, .support (SupportBatch3.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok14 (by rfl) (by rfl))⟩,
  ⟨877, .support (SupportBatch3.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok14 (by rfl) (by rfl))⟩,
  ⟨878, .support (SupportBatch3.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok15 (by rfl) (by rfl))⟩,
  ⟨879, .support (SupportBatch3.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok15 (by rfl) (by rfl))⟩,
  ⟨880, .support (SupportBatch3.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok15 (by rfl) (by rfl))⟩,
  ⟨881, .support (SupportBatch3.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok15 (by rfl) (by rfl))⟩,
  ⟨882, .support (SupportBatch3.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok16 (by rfl) (by rfl))⟩,
  ⟨883, .support (SupportBatch3.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok16 (by rfl) (by rfl))⟩,
  ⟨884, .support (SupportBatch3.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok16 (by rfl) (by rfl))⟩,
  ⟨885, .support (SupportBatch3.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok16 (by rfl) (by rfl))⟩,
  ⟨887, .support (SupportBatch3.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok17 (by rfl) (by rfl))⟩,
  ⟨888, .support (SupportBatch3.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok17 (by rfl) (by rfl))⟩,
  ⟨889, .support (SupportBatch3.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok17 (by rfl) (by rfl))⟩,
  ⟨890, .support (SupportBatch3.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok17 (by rfl) (by rfl))⟩,
  ⟨892, .support (SupportBatch3.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok18 (by rfl) (by rfl))⟩,
  ⟨894, .support (SupportBatch3.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok18 (by rfl) (by rfl))⟩,
  ⟨895, .support (SupportBatch3.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok18 (by rfl) (by rfl))⟩,
  ⟨896, .support (SupportBatch3.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok18 (by rfl) (by rfl))⟩,
  ⟨897, .support (SupportBatch3.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok19 (by rfl) (by rfl))⟩,
  ⟨898, .support (SupportBatch3.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok19 (by rfl) (by rfl))⟩,
  ⟨899, .support (SupportBatch3.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok19 (by rfl) (by rfl))⟩,
  ⟨900, .support (SupportBatch3.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok19 (by rfl) (by rfl))⟩,
  ⟨901, .support (SupportBatch3.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok20 (by rfl) (by rfl))⟩,
  ⟨903, .support (SupportBatch3.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok20 (by rfl) (by rfl))⟩,
  ⟨904, .support (SupportBatch3.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok20 (by rfl) (by rfl))⟩,
  ⟨905, .support (SupportBatch3.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok20 (by rfl) (by rfl))⟩,
  ⟨906, .support (SupportBatch3.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok21 (by rfl) (by rfl))⟩,
  ⟨907, .support (SupportBatch3.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok21 (by rfl) (by rfl))⟩,
  ⟨908, .support (SupportBatch3.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok21 (by rfl) (by rfl))⟩,
  ⟨909, .support (SupportBatch3.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok21 (by rfl) (by rfl))⟩,
  ⟨910, .support (SupportBatch3.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok22 (by rfl) (by rfl))⟩,
  ⟨911, .support (SupportBatch3.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok22 (by rfl) (by rfl))⟩,
  ⟨913, .support (SupportBatch3.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok22 (by rfl) (by rfl))⟩,
  ⟨916, .support (SupportBatch3.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok23 (by rfl) (by rfl))⟩,
  ⟨917, .support (SupportBatch3.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block11.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block11.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes11
