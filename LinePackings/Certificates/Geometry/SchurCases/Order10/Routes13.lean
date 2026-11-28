module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block13
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch1

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes13
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨1075, .support (SupportBatch1.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok26 (by rfl) (by rfl))⟩,
  ⟨1077, .support (SupportBatch1.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok26 (by rfl) (by rfl))⟩,
  ⟨1078, .support (SupportBatch1.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok26 (by rfl) (by rfl))⟩,
  ⟨1083, .support (SupportBatch1.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok27 (by rfl) (by rfl))⟩,
  ⟨1084, .support (SupportBatch1.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok27 (by rfl) (by rfl))⟩,
  ⟨1089, .support (SupportBatch1.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok27 (by rfl) (by rfl))⟩,
  ⟨1094, .support (SupportBatch1.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok27 (by rfl) (by rfl))⟩,
  ⟨1095, .support (SupportBatch1.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok28 (by rfl) (by rfl))⟩,
  ⟨1096, .support (SupportBatch1.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok28 (by rfl) (by rfl))⟩,
  ⟨1098, .support (SupportBatch1.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok28 (by rfl) (by rfl))⟩,
  ⟨1101, .support (SupportBatch1.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok28 (by rfl) (by rfl))⟩,
  ⟨1105, .support (SupportBatch1.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok29 (by rfl) (by rfl))⟩,
  ⟨1111, .support (SupportBatch1.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok29 (by rfl) (by rfl))⟩,
  ⟨1112, .support (SupportBatch1.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok29 (by rfl) (by rfl))⟩,
  ⟨1217, .support (SupportBatch1.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok29 (by rfl) (by rfl))⟩,
  ⟨1218, .support (SupportBatch1.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok30 (by rfl) (by rfl))⟩,
  ⟨1222, .support (SupportBatch1.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok30 (by rfl) (by rfl))⟩,
  ⟨1231, .support (SupportBatch1.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok30 (by rfl) (by rfl))⟩,
  ⟨1232, .support (SupportBatch1.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok30 (by rfl) (by rfl))⟩,
  ⟨1233, .support (SupportBatch1.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok31 (by rfl) (by rfl))⟩,
  ⟨1234, .support (SupportBatch1.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok31 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block13.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block13.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes13
