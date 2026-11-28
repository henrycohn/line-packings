module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block59
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch14

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes59
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨4125, .support (SupportBatch14.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok24 (by rfl) (by rfl))⟩,
  ⟨4126, .support (SupportBatch14.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok24 (by rfl) (by rfl))⟩,
  ⟨4128, .support (SupportBatch14.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok25 (by rfl) (by rfl))⟩,
  ⟨4129, .support (SupportBatch14.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok25 (by rfl) (by rfl))⟩,
  ⟨4130, .support (SupportBatch14.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok25 (by rfl) (by rfl))⟩,
  ⟨4131, .support (SupportBatch14.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok25 (by rfl) (by rfl))⟩,
  ⟨4132, .support (SupportBatch14.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok26 (by rfl) (by rfl))⟩,
  ⟨4133, .support (SupportBatch14.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok26 (by rfl) (by rfl))⟩,
  ⟨4134, .support (SupportBatch14.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok26 (by rfl) (by rfl))⟩,
  ⟨4137, .support (SupportBatch14.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok27 (by rfl) (by rfl))⟩,
  ⟨4143, .support (SupportBatch14.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok28 (by rfl) (by rfl))⟩,
  ⟨4144, .support (SupportBatch14.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok29 (by rfl) (by rfl))⟩,
  ⟨4148, .support (SupportBatch14.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok29 (by rfl) (by rfl))⟩,
  ⟨4149, .support (SupportBatch14.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok29 (by rfl) (by rfl))⟩,
  ⟨4150, .support (SupportBatch14.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok30 (by rfl) (by rfl))⟩,
  ⟨4151, .support (SupportBatch14.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok30 (by rfl) (by rfl))⟩,
  ⟨4152, .support (SupportBatch14.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok30 (by rfl) (by rfl))⟩,
  ⟨4154, .support (SupportBatch14.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok30 (by rfl) (by rfl))⟩,
  ⟨4155, .support (SupportBatch14.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok31 (by rfl) (by rfl))⟩,
  ⟨4156, .support (SupportBatch14.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok31 (by rfl) (by rfl))⟩,
  ⟨4157, .support (SupportBatch14.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok31 (by rfl) (by rfl))⟩,
  ⟨4158, .support (SupportBatch14.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok31 (by rfl) (by rfl))⟩,
  ⟨4159, .support (SupportBatch14.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok32 (by rfl) (by rfl))⟩,
  ⟨4160, .support (SupportBatch14.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok32 (by rfl) (by rfl))⟩,
  ⟨4161, .support (SupportBatch14.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok32 (by rfl) (by rfl))⟩,
  ⟨4162, .support (SupportBatch14.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok32 (by rfl) (by rfl))⟩,
  ⟨4163, .support (SupportBatch14.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok33 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block59.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block59.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes59
