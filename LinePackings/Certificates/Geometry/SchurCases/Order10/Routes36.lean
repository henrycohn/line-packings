module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block36
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch4

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes36
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨2838, .support (SupportBatch4.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok11 (by rfl) (by rfl))⟩,
  ⟨2840, .support (SupportBatch4.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok11 (by rfl) (by rfl))⟩,
  ⟨2845, .support (SupportBatch4.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok11 (by rfl) (by rfl))⟩,
  ⟨2852, .support (SupportBatch4.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok12 (by rfl) (by rfl))⟩,
  ⟨2857, .support (SupportBatch4.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok12 (by rfl) (by rfl))⟩,
  ⟨2858, .support (SupportBatch4.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok12 (by rfl) (by rfl))⟩,
  ⟨2860, .support (SupportBatch4.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok12 (by rfl) (by rfl))⟩,
  ⟨2927, .support (SupportBatch4.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok13 (by rfl) (by rfl))⟩,
  ⟨2929, .support (SupportBatch4.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok13 (by rfl) (by rfl))⟩,
  ⟨2950, .support (SupportBatch4.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok13 (by rfl) (by rfl))⟩,
  ⟨2995, .support (SupportBatch4.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok14 (by rfl) (by rfl))⟩,
  ⟨2997, .support (SupportBatch4.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok14 (by rfl) (by rfl))⟩,
  ⟨3003, .support (SupportBatch4.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok15 (by rfl) (by rfl))⟩,
  ⟨3007, .support (SupportBatch4.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok15 (by rfl) (by rfl))⟩,
  ⟨3009, .support (SupportBatch4.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok15 (by rfl) (by rfl))⟩,
  ⟨3016, .support (SupportBatch4.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok15 (by rfl) (by rfl))⟩,
  ⟨3017, .support (SupportBatch4.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok16 (by rfl) (by rfl))⟩,
  ⟨3035, .support (SupportBatch4.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok16 (by rfl) (by rfl))⟩,
  ⟨3047, .support (SupportBatch4.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok16 (by rfl) (by rfl))⟩,
  ⟨3063, .positive (stress1Chunk_sound StressBatch0.ok9 3063 (by decide))⟩,
  ⟨3064, .support (SupportBatch4.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok17 (by rfl) (by rfl))⟩,
  ⟨3065, .support (SupportBatch4.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok17 (by rfl) (by rfl))⟩,
  ⟨3069, .support (SupportBatch4.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok17 (by rfl) (by rfl))⟩,
  ⟨3074, .support (SupportBatch4.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok17 (by rfl) (by rfl))⟩,
  ⟨3076, .support (SupportBatch4.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok18 (by rfl) (by rfl))⟩,
  ⟨3077, .support (SupportBatch4.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok18 (by rfl) (by rfl))⟩,
  ⟨3078, .support (SupportBatch4.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok18 (by rfl) (by rfl))⟩,
  ⟨3082, .support (SupportBatch4.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok18 (by rfl) (by rfl))⟩,
  ⟨3095, .support (SupportBatch4.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok19 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block36.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block36.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes36
