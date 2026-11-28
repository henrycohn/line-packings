module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block437
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch86

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes437
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨26254, .support (SupportBatch86.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok11 (by rfl) (by rfl))⟩,
  ⟨26255, .support (SupportBatch86.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok11 (by rfl) (by rfl))⟩,
  ⟨26256, .support (SupportBatch86.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok11 (by rfl) (by rfl))⟩,
  ⟨26257, .support (SupportBatch86.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok11 (by rfl) (by rfl))⟩,
  ⟨26258, .support (SupportBatch86.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok12 (by rfl) (by rfl))⟩,
  ⟨26259, .support (SupportBatch86.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok12 (by rfl) (by rfl))⟩,
  ⟨26262, .support (SupportBatch86.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok12 (by rfl) (by rfl))⟩,
  ⟨26266, .support (SupportBatch86.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok12 (by rfl) (by rfl))⟩,
  ⟨26267, .support (SupportBatch86.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok13 (by rfl) (by rfl))⟩,
  ⟨26269, .support (SupportBatch86.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok13 (by rfl) (by rfl))⟩,
  ⟨26270, .support (SupportBatch86.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok13 (by rfl) (by rfl))⟩,
  ⟨26271, .support (SupportBatch86.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok13 (by rfl) (by rfl))⟩,
  ⟨26272, .support (SupportBatch86.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok14 (by rfl) (by rfl))⟩,
  ⟨26307, .support (SupportBatch86.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok16 (by rfl) (by rfl))⟩,
  ⟨26327, .support (SupportBatch86.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok17 (by rfl) (by rfl))⟩,
  ⟨26332, .support (SupportBatch86.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok17 (by rfl) (by rfl))⟩,
  ⟨26333, .support (SupportBatch86.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok18 (by rfl) (by rfl))⟩,
  ⟨26334, .support (SupportBatch86.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok18 (by rfl) (by rfl))⟩,
  ⟨26335, .support (SupportBatch86.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok18 (by rfl) (by rfl))⟩,
  ⟨26336, .support (SupportBatch86.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok18 (by rfl) (by rfl))⟩,
  ⟨26337, .support (SupportBatch86.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok19 (by rfl) (by rfl))⟩,
  ⟨26343, .support (SupportBatch86.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok19 (by rfl) (by rfl))⟩,
  ⟨26347, .support (SupportBatch86.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok19 (by rfl) (by rfl))⟩,
  ⟨26355, .support (SupportBatch86.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok20 (by rfl) (by rfl))⟩,
  ⟨26372, .support (SupportBatch86.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok24 (by rfl) (by rfl))⟩,
  ⟨26388, .support (SupportBatch86.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok25 (by rfl) (by rfl))⟩,
  ⟨26390, .support (SupportBatch86.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok26 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block437.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block437.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes437
