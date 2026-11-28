module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block415
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch81

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes415
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨23310, .support (SupportBatch81.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok18 (by rfl) (by rfl))⟩,
  ⟨23312, .support (SupportBatch81.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok19 (by rfl) (by rfl))⟩,
  ⟨23315, .support (SupportBatch81.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok19 (by rfl) (by rfl))⟩,
  ⟨23321, .support (SupportBatch81.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch81.ok19 (by rfl) (by rfl))⟩,
  ⟨23323, .support (SupportBatch81.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok19 (by rfl) (by rfl))⟩,
  ⟨23324, .support (SupportBatch81.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok20 (by rfl) (by rfl))⟩,
  ⟨23325, .support (SupportBatch81.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok20 (by rfl) (by rfl))⟩,
  ⟨23329, .support (SupportBatch81.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch81.ok20 (by rfl) (by rfl))⟩,
  ⟨23331, .support (SupportBatch81.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok20 (by rfl) (by rfl))⟩,
  ⟨23333, .support (SupportBatch81.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok21 (by rfl) (by rfl))⟩,
  ⟨23338, .support (SupportBatch81.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok21 (by rfl) (by rfl))⟩,
  ⟨23347, .support (SupportBatch81.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok22 (by rfl) (by rfl))⟩,
  ⟨23353, .support (SupportBatch81.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok23 (by rfl) (by rfl))⟩,
  ⟨23354, .support (SupportBatch81.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok23 (by rfl) (by rfl))⟩,
  ⟨23355, .support (SupportBatch81.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch81.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block415.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block415.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes415
