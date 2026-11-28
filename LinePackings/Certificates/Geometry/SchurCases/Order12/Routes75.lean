module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block75
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch18

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes75
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5222, .support (SupportBatch18.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok16 (by rfl) (by rfl))⟩,
  ⟨5223, .support (SupportBatch18.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok17 (by rfl) (by rfl))⟩,
  ⟨5224, .support (SupportBatch18.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok17 (by rfl) (by rfl))⟩,
  ⟨5226, .support (SupportBatch18.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok17 (by rfl) (by rfl))⟩,
  ⟨5227, .support (SupportBatch18.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok17 (by rfl) (by rfl))⟩,
  ⟨5228, .support (SupportBatch18.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok18 (by rfl) (by rfl))⟩,
  ⟨5229, .support (SupportBatch18.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok18 (by rfl) (by rfl))⟩,
  ⟨5230, .support (SupportBatch18.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok18 (by rfl) (by rfl))⟩,
  ⟨5231, .support (SupportBatch18.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok18 (by rfl) (by rfl))⟩,
  ⟨5232, .support (SupportBatch18.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok19 (by rfl) (by rfl))⟩,
  ⟨5233, .support (SupportBatch18.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok19 (by rfl) (by rfl))⟩,
  ⟨5234, .support (SupportBatch18.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok19 (by rfl) (by rfl))⟩,
  ⟨5235, .support (SupportBatch18.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok19 (by rfl) (by rfl))⟩,
  ⟨5236, .support (SupportBatch18.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok20 (by rfl) (by rfl))⟩,
  ⟨5237, .support (SupportBatch18.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok20 (by rfl) (by rfl))⟩,
  ⟨5238, .positive (stress1Chunk_sound StressBatch1.ok6 5238 (by decide))⟩,
  ⟨5239, .support (SupportBatch18.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok20 (by rfl) (by rfl))⟩,
  ⟨5240, .support (SupportBatch18.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok20 (by rfl) (by rfl))⟩,
  ⟨5241, .support (SupportBatch18.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok21 (by rfl) (by rfl))⟩,
  ⟨5242, .support (SupportBatch18.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok21 (by rfl) (by rfl))⟩,
  ⟨5243, .support (SupportBatch18.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok21 (by rfl) (by rfl))⟩,
  ⟨5244, .support (SupportBatch18.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok21 (by rfl) (by rfl))⟩,
  ⟨5245, .support (SupportBatch18.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok22 (by rfl) (by rfl))⟩,
  ⟨5246, .support (SupportBatch18.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok22 (by rfl) (by rfl))⟩,
  ⟨5247, .support (SupportBatch18.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok22 (by rfl) (by rfl))⟩,
  ⟨5248, .support (SupportBatch18.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok22 (by rfl) (by rfl))⟩,
  ⟨5249, .support (SupportBatch18.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok23 (by rfl) (by rfl))⟩,
  ⟨5250, .support (SupportBatch18.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok23 (by rfl) (by rfl))⟩,
  ⟨5251, .support (SupportBatch18.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok23 (by rfl) (by rfl))⟩,
  ⟨5252, .support (SupportBatch18.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok23 (by rfl) (by rfl))⟩,
  ⟨5253, .support (SupportBatch18.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok24 (by rfl) (by rfl))⟩,
  ⟨5254, .support (SupportBatch18.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok24 (by rfl) (by rfl))⟩,
  ⟨5258, .support (SupportBatch18.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok24 (by rfl) (by rfl))⟩,
  ⟨5259, .support (SupportBatch18.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok24 (by rfl) (by rfl))⟩,
  ⟨5260, .support (SupportBatch18.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok25 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block75.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block75.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes75
