module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block274
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch57

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes274
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15851, .support (SupportBatch57.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok20 (by rfl) (by rfl))⟩,
  ⟨15852, .support (SupportBatch57.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok20 (by rfl) (by rfl))⟩,
  ⟨15854, .support (SupportBatch57.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok21 (by rfl) (by rfl))⟩,
  ⟨15857, .support (SupportBatch57.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok21 (by rfl) (by rfl))⟩,
  ⟨15858, .support (SupportBatch57.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok22 (by rfl) (by rfl))⟩,
  ⟨15859, .support (SupportBatch57.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok22 (by rfl) (by rfl))⟩,
  ⟨15860, .support (SupportBatch57.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok22 (by rfl) (by rfl))⟩,
  ⟨15861, .support (SupportBatch57.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok22 (by rfl) (by rfl))⟩,
  ⟨15862, .support (SupportBatch57.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok23 (by rfl) (by rfl))⟩,
  ⟨15864, .support (SupportBatch57.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok23 (by rfl) (by rfl))⟩,
  ⟨15865, .support (SupportBatch57.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok23 (by rfl) (by rfl))⟩,
  ⟨15866, .support (SupportBatch57.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok23 (by rfl) (by rfl))⟩,
  ⟨15867, .support (SupportBatch57.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok24 (by rfl) (by rfl))⟩,
  ⟨15868, .support (SupportBatch57.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok24 (by rfl) (by rfl))⟩,
  ⟨15871, .support (SupportBatch57.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok24 (by rfl) (by rfl))⟩,
  ⟨15872, .support (SupportBatch57.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok24 (by rfl) (by rfl))⟩,
  ⟨15873, .support (SupportBatch57.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok25 (by rfl) (by rfl))⟩,
  ⟨15874, .support (SupportBatch57.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok25 (by rfl) (by rfl))⟩,
  ⟨15875, .support (SupportBatch57.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok25 (by rfl) (by rfl))⟩,
  ⟨15876, .support (SupportBatch57.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok25 (by rfl) (by rfl))⟩,
  ⟨15877, .support (SupportBatch57.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok26 (by rfl) (by rfl))⟩,
  ⟨15878, .support (SupportBatch57.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok26 (by rfl) (by rfl))⟩,
  ⟨15879, .support (SupportBatch57.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok26 (by rfl) (by rfl))⟩,
  ⟨15880, .support (SupportBatch57.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok26 (by rfl) (by rfl))⟩,
  ⟨15881, .support (SupportBatch57.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok27 (by rfl) (by rfl))⟩,
  ⟨15882, .support (SupportBatch57.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok27 (by rfl) (by rfl))⟩,
  ⟨15883, .support (SupportBatch57.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok27 (by rfl) (by rfl))⟩,
  ⟨15884, .support (SupportBatch57.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok27 (by rfl) (by rfl))⟩,
  ⟨15885, .support (SupportBatch57.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok28 (by rfl) (by rfl))⟩,
  ⟨15886, .support (SupportBatch57.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok28 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block274.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block274.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes274
