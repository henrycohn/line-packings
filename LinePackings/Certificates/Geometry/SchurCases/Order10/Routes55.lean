module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block55
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch6

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes55
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨4260, .positive (stress1Chunk_sound StressBatch0.ok11 4260 (by decide))⟩,
  ⟨4261, .support (SupportBatch6.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok17 (by rfl) (by rfl))⟩,
  ⟨4262, .support (SupportBatch6.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok17 (by rfl) (by rfl))⟩,
  ⟨4264, .support (SupportBatch6.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok17 (by rfl) (by rfl))⟩,
  ⟨4271, .support (SupportBatch6.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok17 (by rfl) (by rfl))⟩,
  ⟨4273, .support (SupportBatch6.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok18 (by rfl) (by rfl))⟩,
  ⟨4274, .positive (stress1Chunk_sound StressBatch0.ok12 4274 (by decide))⟩,
  ⟨4275, .support (SupportBatch6.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok18 (by rfl) (by rfl))⟩,
  ⟨4276, .positive (stress1Chunk_sound StressBatch0.ok12 4276 (by decide))⟩,
  ⟨4277, .support (SupportBatch6.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok18 (by rfl) (by rfl))⟩,
  ⟨4278, .support (SupportBatch6.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok18 (by rfl) (by rfl))⟩,
  ⟨4279, .support (SupportBatch6.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok19 (by rfl) (by rfl))⟩,
  ⟨4280, .support (SupportBatch6.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok19 (by rfl) (by rfl))⟩,
  ⟨4282, .support (SupportBatch6.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok19 (by rfl) (by rfl))⟩,
  ⟨4284, .support (SupportBatch6.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok19 (by rfl) (by rfl))⟩,
  ⟨4287, .support (SupportBatch6.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok20 (by rfl) (by rfl))⟩,
  ⟨4288, .support (SupportBatch6.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok20 (by rfl) (by rfl))⟩,
  ⟨4291, .support (SupportBatch6.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok20 (by rfl) (by rfl))⟩,
  ⟨4294, .positive (stress1Chunk_sound StressBatch0.ok12 4294 (by decide))⟩,
  ⟨4295, .support (SupportBatch6.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok20 (by rfl) (by rfl))⟩,
  ⟨4296, .support (SupportBatch6.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok21 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block55.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block55.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes55
