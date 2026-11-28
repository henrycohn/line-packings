module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block43
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch5

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes43
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨3636, .support (SupportBatch5.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok5 (by rfl) (by rfl))⟩,
  ⟨3639, .support (SupportBatch5.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok5 (by rfl) (by rfl))⟩,
  ⟨3640, .support (SupportBatch5.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok5 (by rfl) (by rfl))⟩,
  ⟨3641, .support (SupportBatch5.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok6 (by rfl) (by rfl))⟩,
  ⟨3642, .support (SupportBatch5.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok6 (by rfl) (by rfl))⟩,
  ⟨3644, .support (SupportBatch5.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok6 (by rfl) (by rfl))⟩,
  ⟨3647, .support (SupportBatch5.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok6 (by rfl) (by rfl))⟩,
  ⟨3648, .positive (stress1Chunk_sound StressBatch0.ok9 3648 (by decide))⟩,
  ⟨3649, .support (SupportBatch5.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok7 (by rfl) (by rfl))⟩,
  ⟨3650, .support (SupportBatch5.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok7 (by rfl) (by rfl))⟩,
  ⟨3651, .support (SupportBatch5.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok7 (by rfl) (by rfl))⟩,
  ⟨3652, .support (SupportBatch5.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok7 (by rfl) (by rfl))⟩,
  ⟨3654, .support (SupportBatch5.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok8 (by rfl) (by rfl))⟩,
  ⟨3656, .support (SupportBatch5.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok8 (by rfl) (by rfl))⟩,
  ⟨3659, .support (SupportBatch5.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok8 (by rfl) (by rfl))⟩,
  ⟨3660, .support (SupportBatch5.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok8 (by rfl) (by rfl))⟩,
  ⟨3661, .support (SupportBatch5.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok9 (by rfl) (by rfl))⟩,
  ⟨3662, .support (SupportBatch5.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok9 (by rfl) (by rfl))⟩,
  ⟨3666, .support (SupportBatch5.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok9 (by rfl) (by rfl))⟩,
  ⟨3703, .positive (stress1Chunk_sound StressBatch0.ok9 3703 (by decide))⟩,
  ⟨3704, .support (SupportBatch5.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok9 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block43.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block43.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes43
