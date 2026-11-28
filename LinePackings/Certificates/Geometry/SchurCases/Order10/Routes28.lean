module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block28
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch3

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes28
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨2481, .support (SupportBatch3.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok16 (by rfl) (by rfl))⟩,
  ⟨2483, .support (SupportBatch3.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok17 (by rfl) (by rfl))⟩,
  ⟨2486, .support (SupportBatch3.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok17 (by rfl) (by rfl))⟩,
  ⟨2493, .support (SupportBatch3.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok17 (by rfl) (by rfl))⟩,
  ⟨2500, .positive (stress1Chunk_sound StressBatch0.ok7 2500 (by decide))⟩,
  ⟨2501, .positive (stress1Chunk_sound StressBatch0.ok7 2501 (by decide))⟩,
  ⟨2502, .support (SupportBatch3.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok18 (by rfl) (by rfl))⟩,
  ⟨2503, .support (SupportBatch3.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok19 (by rfl) (by rfl))⟩,
  ⟨2509, .support (SupportBatch3.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok20 (by rfl) (by rfl))⟩,
  ⟨2517, .support (SupportBatch3.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok20 (by rfl) (by rfl))⟩,
  ⟨2519, .positive (stress1Chunk_sound StressBatch0.ok7 2519 (by decide))⟩,
  ⟨2520, .support (SupportBatch3.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok20 (by rfl) (by rfl))⟩,
  ⟨2521, .support (SupportBatch3.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok21 (by rfl) (by rfl))⟩,
  ⟨2526, .support (SupportBatch3.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok21 (by rfl) (by rfl))⟩,
  ⟨2528, .support (SupportBatch3.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok21 (by rfl) (by rfl))⟩,
  ⟨2529, .support (SupportBatch3.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok22 (by rfl) (by rfl))⟩,
  ⟨2539, .positive (stress1Chunk_sound StressBatch0.ok7 2539 (by decide))⟩,
  ⟨2540, .support (SupportBatch3.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok22 (by rfl) (by rfl))⟩,
  ⟨2541, .support (SupportBatch3.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok22 (by rfl) (by rfl))⟩,
  ⟨2543, .support (SupportBatch3.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok23 (by rfl) (by rfl))⟩,
  ⟨2547, .support (SupportBatch3.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block28.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block28.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes28
