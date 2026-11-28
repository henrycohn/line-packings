module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block428
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch84

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes428
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨25164, .support (SupportBatch84.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok14 (by rfl) (by rfl))⟩,
  ⟨25168, .support (SupportBatch84.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok14 (by rfl) (by rfl))⟩,
  ⟨25170, .support (SupportBatch84.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok14 (by rfl) (by rfl))⟩,
  ⟨25253, .support (SupportBatch84.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok15 (by rfl) (by rfl))⟩,
  ⟨25256, .support (SupportBatch84.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok15 (by rfl) (by rfl))⟩,
  ⟨25257, .support (SupportBatch84.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok15 (by rfl) (by rfl))⟩,
  ⟨25258, .support (SupportBatch84.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok16 (by rfl) (by rfl))⟩,
  ⟨25265, .support (SupportBatch84.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok16 (by rfl) (by rfl))⟩,
  ⟨25268, .support (SupportBatch84.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok16 (by rfl) (by rfl))⟩,
  ⟨25271, .support (SupportBatch84.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok16 (by rfl) (by rfl))⟩,
  ⟨25272, .support (SupportBatch84.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok17 (by rfl) (by rfl))⟩,
  ⟨25276, .support (SupportBatch84.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok17 (by rfl) (by rfl))⟩,
  ⟨25278, .support (SupportBatch84.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok17 (by rfl) (by rfl))⟩,
  ⟨25280, .support (SupportBatch84.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok17 (by rfl) (by rfl))⟩,
  ⟨25283, .support (SupportBatch84.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok18 (by rfl) (by rfl))⟩,
  ⟨25300, .support (SupportBatch84.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok19 (by rfl) (by rfl))⟩,
  ⟨25310, .support (SupportBatch84.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok21 (by rfl) (by rfl))⟩,
  ⟨25325, .support (SupportBatch84.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok21 (by rfl) (by rfl))⟩,
  ⟨25331, .support (SupportBatch84.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok21 (by rfl) (by rfl))⟩,
  ⟨25339, .support (SupportBatch84.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok22 (by rfl) (by rfl))⟩,
  ⟨25340, .support (SupportBatch84.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok22 (by rfl) (by rfl))⟩,
  ⟨25342, .support (SupportBatch84.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok22 (by rfl) (by rfl))⟩,
  ⟨25348, .support (SupportBatch84.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok22 (by rfl) (by rfl))⟩,
  ⟨25350, .support (SupportBatch84.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok23 (by rfl) (by rfl))⟩,
  ⟨25351, .support (SupportBatch84.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok23 (by rfl) (by rfl))⟩,
  ⟨25352, .support (SupportBatch84.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok23 (by rfl) (by rfl))⟩,
  ⟨25357, .support (SupportBatch84.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok23 (by rfl) (by rfl))⟩,
  ⟨25359, .support (SupportBatch84.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok24 (by rfl) (by rfl))⟩,
  ⟨25370, .support (SupportBatch84.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok24 (by rfl) (by rfl))⟩,
  ⟨25376, .support (SupportBatch84.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok24 (by rfl) (by rfl))⟩,
  ⟨25383, .support (SupportBatch84.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok24 (by rfl) (by rfl))⟩,
  ⟨25387, .support (SupportBatch84.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok25 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block428.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block428.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes428
