module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block32
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch3

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes32
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨2695, .support (SupportBatch3.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok40 (by rfl) (by rfl))⟩,
  ⟨2696, .support (SupportBatch3.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok41 (by rfl) (by rfl))⟩,
  ⟨2703, .support (SupportBatch3.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok41 (by rfl) (by rfl))⟩,
  ⟨2704, .support (SupportBatch3.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok41 (by rfl) (by rfl))⟩,
  ⟨2705, .support (SupportBatch3.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok41 (by rfl) (by rfl))⟩,
  ⟨2706, .support (SupportBatch3.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok42 (by rfl) (by rfl))⟩,
  ⟨2708, .positive (stress1Chunk_sound StressBatch0.ok8 2708 (by decide))⟩,
  ⟨2709, .support (SupportBatch3.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok42 (by rfl) (by rfl))⟩,
  ⟨2710, .positive (stress1Chunk_sound StressBatch0.ok8 2710 (by decide))⟩,
  ⟨2711, .support (SupportBatch3.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok42 (by rfl) (by rfl))⟩,
  ⟨2712, .support (SupportBatch3.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok42 (by rfl) (by rfl))⟩,
  ⟨2713, .support (SupportBatch3.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok43 (by rfl) (by rfl))⟩,
  ⟨2714, .support (SupportBatch3.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok43 (by rfl) (by rfl))⟩,
  ⟨2715, .support (SupportBatch3.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok43 (by rfl) (by rfl))⟩,
  ⟨2716, .support (SupportBatch3.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok43 (by rfl) (by rfl))⟩,
  ⟨2718, .support (SupportBatch3.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok44 (by rfl) (by rfl))⟩,
  ⟨2721, .support (SupportBatch3.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok44 (by rfl) (by rfl))⟩,
  ⟨2722, .support (SupportBatch3.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok44 (by rfl) (by rfl))⟩,
  ⟨2723, .support (SupportBatch3.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok44 (by rfl) (by rfl))⟩,
  ⟨2724, .support (SupportBatch3.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok45 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block32.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block32.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes32
