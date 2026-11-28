module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block45
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch5

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes45
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨3751, .support (SupportBatch5.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok15 (by rfl) (by rfl))⟩,
  ⟨3752, .support (SupportBatch5.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok15 (by rfl) (by rfl))⟩,
  ⟨3755, .positive (stress1Chunk_sound StressBatch0.ok10 3755 (by decide))⟩,
  ⟨3756, .support (SupportBatch5.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok16 (by rfl) (by rfl))⟩,
  ⟨3757, .support (SupportBatch5.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok16 (by rfl) (by rfl))⟩,
  ⟨3769, .support (SupportBatch5.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok17 (by rfl) (by rfl))⟩,
  ⟨3770, .support (SupportBatch5.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok17 (by rfl) (by rfl))⟩,
  ⟨3771, .positive (stress1Chunk_sound StressBatch0.ok10 3771 (by decide))⟩,
  ⟨3772, .support (SupportBatch5.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok17 (by rfl) (by rfl))⟩,
  ⟨3773, .support (SupportBatch5.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok17 (by rfl) (by rfl))⟩,
  ⟨3775, .positive (stress1Chunk_sound StressBatch0.ok10 3775 (by decide))⟩,
  ⟨3784, .support (SupportBatch5.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok18 (by rfl) (by rfl))⟩,
  ⟨3785, .positive (stress1Chunk_sound StressBatch0.ok10 3785 (by decide))⟩,
  ⟨3787, .support (SupportBatch5.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok18 (by rfl) (by rfl))⟩,
  ⟨3789, .support (SupportBatch5.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok18 (by rfl) (by rfl))⟩,
  ⟨3790, .positive (stress1Chunk_sound StressBatch0.ok10 3790 (by decide))⟩,
  ⟨3798, .support (SupportBatch5.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok19 (by rfl) (by rfl))⟩,
  ⟨3816, .support (SupportBatch5.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok19 (by rfl) (by rfl))⟩,
  ⟨3819, .support (SupportBatch5.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok19 (by rfl) (by rfl))⟩,
  ⟨3820, .support (SupportBatch5.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok19 (by rfl) (by rfl))⟩,
  ⟨3824, .support (SupportBatch5.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok20 (by rfl) (by rfl))⟩,
  ⟨3826, .support (SupportBatch5.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok20 (by rfl) (by rfl))⟩,
  ⟨3832, .support (SupportBatch5.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok20 (by rfl) (by rfl))⟩,
  ⟨3848, .support (SupportBatch5.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok21 (by rfl) (by rfl))⟩,
  ⟨3849, .support (SupportBatch5.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok21 (by rfl) (by rfl))⟩,
  ⟨3851, .support (SupportBatch5.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok21 (by rfl) (by rfl))⟩,
  ⟨3852, .support (SupportBatch5.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok21 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block45.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block45.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes45
