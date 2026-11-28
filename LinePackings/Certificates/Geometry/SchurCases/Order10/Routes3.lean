module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block3
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch0

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes3
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨271, .support (SupportBatch0.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok19 (by rfl) (by rfl))⟩,
  ⟨284, .positive (stress1Chunk_sound StressBatch0.ok2 284 (by decide))⟩,
  ⟨286, .support (SupportBatch0.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok19 (by rfl) (by rfl))⟩,
  ⟨287, .support (SupportBatch0.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok20 (by rfl) (by rfl))⟩,
  ⟨289, .support (SupportBatch0.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok20 (by rfl) (by rfl))⟩,
  ⟨290, .support (SupportBatch0.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok20 (by rfl) (by rfl))⟩,
  ⟨292, .support (SupportBatch0.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok21 (by rfl) (by rfl))⟩,
  ⟨293, .positive (stress1Chunk_sound StressBatch0.ok2 293 (by decide))⟩,
  ⟨294, .support (SupportBatch0.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok21 (by rfl) (by rfl))⟩,
  ⟨295, .support (SupportBatch0.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok21 (by rfl) (by rfl))⟩,
  ⟨296, .support (SupportBatch0.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok21 (by rfl) (by rfl))⟩,
  ⟨297, .support (SupportBatch0.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok22 (by rfl) (by rfl))⟩,
  ⟨298, .support (SupportBatch0.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok22 (by rfl) (by rfl))⟩,
  ⟨300, .support (SupportBatch0.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok22 (by rfl) (by rfl))⟩,
  ⟨301, .positive (stress1Chunk_sound StressBatch0.ok2 301 (by decide))⟩,
  ⟨302, .support (SupportBatch0.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok22 (by rfl) (by rfl))⟩,
  ⟨305, .support (SupportBatch0.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok23 (by rfl) (by rfl))⟩,
  ⟨306, .support (SupportBatch0.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok23 (by rfl) (by rfl))⟩,
  ⟨307, .support (SupportBatch0.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok23 (by rfl) (by rfl))⟩,
  ⟨321, .support (SupportBatch0.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok23 (by rfl) (by rfl))⟩,
  ⟨323, .support (SupportBatch0.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok24 (by rfl) (by rfl))⟩,
  ⟨326, .support (SupportBatch0.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok24 (by rfl) (by rfl))⟩,
  ⟨328, .support (SupportBatch0.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok24 (by rfl) (by rfl))⟩,
  ⟨332, .support (SupportBatch0.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok24 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block3.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block3.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes3
