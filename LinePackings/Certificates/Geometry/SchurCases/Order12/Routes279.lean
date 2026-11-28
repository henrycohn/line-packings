module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block279
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch58

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes279
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨16195, .support (SupportBatch58.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok24 (by rfl) (by rfl))⟩,
  ⟨16200, .support (SupportBatch58.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok25 (by rfl) (by rfl))⟩,
  ⟨16204, .support (SupportBatch58.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok25 (by rfl) (by rfl))⟩,
  ⟨16215, .support (SupportBatch58.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok26 (by rfl) (by rfl))⟩,
  ⟨16217, .support (SupportBatch58.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok26 (by rfl) (by rfl))⟩,
  ⟨16218, .support (SupportBatch58.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok27 (by rfl) (by rfl))⟩,
  ⟨16220, .support (SupportBatch58.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok27 (by rfl) (by rfl))⟩,
  ⟨16221, .support (SupportBatch58.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok27 (by rfl) (by rfl))⟩,
  ⟨16237, .support (SupportBatch58.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok27 (by rfl) (by rfl))⟩,
  ⟨16238, .support (SupportBatch58.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok28 (by rfl) (by rfl))⟩,
  ⟨16249, .support (SupportBatch58.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok28 (by rfl) (by rfl))⟩,
  ⟨16250, .support (SupportBatch58.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok28 (by rfl) (by rfl))⟩,
  ⟨16251, .support (SupportBatch58.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok28 (by rfl) (by rfl))⟩,
  ⟨16257, .support (SupportBatch58.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok29 (by rfl) (by rfl))⟩,
  ⟨16259, .support (SupportBatch58.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok29 (by rfl) (by rfl))⟩,
  ⟨16262, .support (SupportBatch58.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok29 (by rfl) (by rfl))⟩,
  ⟨16264, .support (SupportBatch58.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok29 (by rfl) (by rfl))⟩,
  ⟨16265, .support (SupportBatch58.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok30 (by rfl) (by rfl))⟩,
  ⟨16268, .support (SupportBatch58.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok30 (by rfl) (by rfl))⟩,
  ⟨16269, .support (SupportBatch58.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok30 (by rfl) (by rfl))⟩,
  ⟨16270, .support (SupportBatch58.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok30 (by rfl) (by rfl))⟩,
  ⟨16274, .support (SupportBatch58.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok31 (by rfl) (by rfl))⟩,
  ⟨16284, .support (SupportBatch58.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok31 (by rfl) (by rfl))⟩,
  ⟨16291, .support (SupportBatch58.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok31 (by rfl) (by rfl))⟩,
  ⟨16299, .support (SupportBatch58.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok32 (by rfl) (by rfl))⟩,
  ⟨16304, .support (SupportBatch58.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok32 (by rfl) (by rfl))⟩,
  ⟨16307, .support (SupportBatch58.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok32 (by rfl) (by rfl))⟩,
  ⟨16308, .support (SupportBatch58.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok33 (by rfl) (by rfl))⟩,
  ⟨16309, .support (SupportBatch58.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok33 (by rfl) (by rfl))⟩,
  ⟨16311, .support (SupportBatch58.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok33 (by rfl) (by rfl))⟩,
  ⟨16312, .support (SupportBatch58.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok33 (by rfl) (by rfl))⟩,
  ⟨16315, .support (SupportBatch58.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok34 (by rfl) (by rfl))⟩,
  ⟨16316, .support (SupportBatch58.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok34 (by rfl) (by rfl))⟩,
  ⟨16317, .support (SupportBatch58.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok34 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block279.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block279.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes279
