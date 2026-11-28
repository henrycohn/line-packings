module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block53
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch13

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes53
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨3898, .support (SupportBatch13.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok22 (by rfl) (by rfl))⟩,
  ⟨3900, .support (SupportBatch13.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok22 (by rfl) (by rfl))⟩,
  ⟨3901, .support (SupportBatch13.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok23 (by rfl) (by rfl))⟩,
  ⟨3902, .support (SupportBatch13.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok23 (by rfl) (by rfl))⟩,
  ⟨3903, .support (SupportBatch13.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok23 (by rfl) (by rfl))⟩,
  ⟨3904, .support (SupportBatch13.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok23 (by rfl) (by rfl))⟩,
  ⟨3905, .support (SupportBatch13.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok24 (by rfl) (by rfl))⟩,
  ⟨3907, .support (SupportBatch13.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok24 (by rfl) (by rfl))⟩,
  ⟨3908, .support (SupportBatch13.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok24 (by rfl) (by rfl))⟩,
  ⟨3909, .support (SupportBatch13.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok24 (by rfl) (by rfl))⟩,
  ⟨3910, .support (SupportBatch13.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok25 (by rfl) (by rfl))⟩,
  ⟨3911, .support (SupportBatch13.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok25 (by rfl) (by rfl))⟩,
  ⟨3912, .support (SupportBatch13.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok25 (by rfl) (by rfl))⟩,
  ⟨3913, .support (SupportBatch13.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok25 (by rfl) (by rfl))⟩,
  ⟨3914, .support (SupportBatch13.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok26 (by rfl) (by rfl))⟩,
  ⟨3915, .support (SupportBatch13.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok26 (by rfl) (by rfl))⟩,
  ⟨3918, .support (SupportBatch13.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok26 (by rfl) (by rfl))⟩,
  ⟨3919, .support (SupportBatch13.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok26 (by rfl) (by rfl))⟩,
  ⟨3921, .support (SupportBatch13.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok27 (by rfl) (by rfl))⟩,
  ⟨3922, .support (SupportBatch13.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok27 (by rfl) (by rfl))⟩,
  ⟨3923, .support (SupportBatch13.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok27 (by rfl) (by rfl))⟩,
  ⟨3925, .support (SupportBatch13.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok28 (by rfl) (by rfl))⟩,
  ⟨3926, .support (SupportBatch13.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok28 (by rfl) (by rfl))⟩,
  ⟨3927, .support (SupportBatch13.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok28 (by rfl) (by rfl))⟩,
  ⟨3928, .support (SupportBatch13.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok28 (by rfl) (by rfl))⟩,
  ⟨3929, .support (SupportBatch13.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block53.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block53.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes53
