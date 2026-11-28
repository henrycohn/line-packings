module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block345
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch69

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes345
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19338, .support (SupportBatch69.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok15 (by rfl) (by rfl))⟩,
  ⟨19347, .support (SupportBatch69.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok16 (by rfl) (by rfl))⟩,
  ⟨19349, .support (SupportBatch69.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok16 (by rfl) (by rfl))⟩,
  ⟨19350, .support (SupportBatch69.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok16 (by rfl) (by rfl))⟩,
  ⟨19351, .support (SupportBatch69.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok16 (by rfl) (by rfl))⟩,
  ⟨19353, .support (SupportBatch69.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok17 (by rfl) (by rfl))⟩,
  ⟨19354, .support (SupportBatch69.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok17 (by rfl) (by rfl))⟩,
  ⟨19359, .support (SupportBatch69.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok18 (by rfl) (by rfl))⟩,
  ⟨19360, .support (SupportBatch69.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok19 (by rfl) (by rfl))⟩,
  ⟨19361, .support (SupportBatch69.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok19 (by rfl) (by rfl))⟩,
  ⟨19366, .support (SupportBatch69.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok19 (by rfl) (by rfl))⟩,
  ⟨19367, .support (SupportBatch69.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok20 (by rfl) (by rfl))⟩,
  ⟨19369, .support (SupportBatch69.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok20 (by rfl) (by rfl))⟩,
  ⟨19370, .support (SupportBatch69.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok20 (by rfl) (by rfl))⟩,
  ⟨19371, .support (SupportBatch69.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok21 (by rfl) (by rfl))⟩,
  ⟨19372, .support (SupportBatch69.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok21 (by rfl) (by rfl))⟩,
  ⟨19374, .support (SupportBatch69.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok21 (by rfl) (by rfl))⟩,
  ⟨19375, .support (SupportBatch69.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok21 (by rfl) (by rfl))⟩,
  ⟨19376, .support (SupportBatch69.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok22 (by rfl) (by rfl))⟩,
  ⟨19377, .support (SupportBatch69.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok22 (by rfl) (by rfl))⟩,
  ⟨19380, .support (SupportBatch69.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok22 (by rfl) (by rfl))⟩,
  ⟨19382, .support (SupportBatch69.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block345.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block345.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes345
