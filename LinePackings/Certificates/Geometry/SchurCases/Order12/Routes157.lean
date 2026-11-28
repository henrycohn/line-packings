module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block157
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch35

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes157
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9837, .support (SupportBatch35.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok20 (by rfl) (by rfl))⟩,
  ⟨9838, .support (SupportBatch35.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok20 (by rfl) (by rfl))⟩,
  ⟨9839, .support (SupportBatch35.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok20 (by rfl) (by rfl))⟩,
  ⟨9840, .support (SupportBatch35.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok21 (by rfl) (by rfl))⟩,
  ⟨9842, .support (SupportBatch35.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok21 (by rfl) (by rfl))⟩,
  ⟨9843, .support (SupportBatch35.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok21 (by rfl) (by rfl))⟩,
  ⟨9844, .support (SupportBatch35.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok21 (by rfl) (by rfl))⟩,
  ⟨9845, .support (SupportBatch35.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok22 (by rfl) (by rfl))⟩,
  ⟨9846, .support (SupportBatch35.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok22 (by rfl) (by rfl))⟩,
  ⟨9847, .support (SupportBatch35.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok22 (by rfl) (by rfl))⟩,
  ⟨9848, .support (SupportBatch35.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok22 (by rfl) (by rfl))⟩,
  ⟨9850, .support (SupportBatch35.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok23 (by rfl) (by rfl))⟩,
  ⟨9851, .support (SupportBatch35.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok23 (by rfl) (by rfl))⟩,
  ⟨9852, .support (SupportBatch35.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok23 (by rfl) (by rfl))⟩,
  ⟨9853, .support (SupportBatch35.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok23 (by rfl) (by rfl))⟩,
  ⟨9854, .support (SupportBatch35.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok24 (by rfl) (by rfl))⟩,
  ⟨9855, .support (SupportBatch35.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok24 (by rfl) (by rfl))⟩,
  ⟨9857, .support (SupportBatch35.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok24 (by rfl) (by rfl))⟩,
  ⟨9858, .support (SupportBatch35.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok24 (by rfl) (by rfl))⟩,
  ⟨9859, .support (SupportBatch35.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok25 (by rfl) (by rfl))⟩,
  ⟨9860, .support (SupportBatch35.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok25 (by rfl) (by rfl))⟩,
  ⟨9861, .support (SupportBatch35.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok25 (by rfl) (by rfl))⟩,
  ⟨9862, .support (SupportBatch35.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok25 (by rfl) (by rfl))⟩,
  ⟨9864, .support (SupportBatch35.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok26 (by rfl) (by rfl))⟩,
  ⟨9865, .support (SupportBatch35.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok26 (by rfl) (by rfl))⟩,
  ⟨9866, .support (SupportBatch35.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok26 (by rfl) (by rfl))⟩,
  ⟨9867, .support (SupportBatch35.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok26 (by rfl) (by rfl))⟩,
  ⟨9868, .support (SupportBatch35.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok27 (by rfl) (by rfl))⟩,
  ⟨9869, .support (SupportBatch35.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok27 (by rfl) (by rfl))⟩,
  ⟨9870, .support (SupportBatch35.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok27 (by rfl) (by rfl))⟩,
  ⟨9872, .support (SupportBatch35.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok27 (by rfl) (by rfl))⟩,
  ⟨9874, .support (SupportBatch35.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok28 (by rfl) (by rfl))⟩,
  ⟨9875, .support (SupportBatch35.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok28 (by rfl) (by rfl))⟩,
  ⟨9876, .support (SupportBatch35.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok28 (by rfl) (by rfl))⟩,
  ⟨9885, .support (SupportBatch35.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok28 (by rfl) (by rfl))⟩,
  ⟨9894, .support (SupportBatch35.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block157.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block157.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes157
