module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block35
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch4

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes35
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨2787, .support (SupportBatch4.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok5 (by rfl) (by rfl))⟩,
  ⟨2788, .support (SupportBatch4.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok6 (by rfl) (by rfl))⟩,
  ⟨2792, .support (SupportBatch4.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok6 (by rfl) (by rfl))⟩,
  ⟨2794, .positive (stress1Chunk_sound StressBatch0.ok8 2794 (by decide))⟩,
  ⟨2795, .support (SupportBatch4.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok6 (by rfl) (by rfl))⟩,
  ⟨2796, .support (SupportBatch4.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok6 (by rfl) (by rfl))⟩,
  ⟨2800, .positive (stress1Chunk_sound StressBatch0.ok8 2800 (by decide))⟩,
  ⟨2802, .support (SupportBatch4.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok7 (by rfl) (by rfl))⟩,
  ⟨2806, .support (SupportBatch4.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok7 (by rfl) (by rfl))⟩,
  ⟨2807, .support (SupportBatch4.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok7 (by rfl) (by rfl))⟩,
  ⟨2809, .support (SupportBatch4.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok8 (by rfl) (by rfl))⟩,
  ⟨2812, .support (SupportBatch4.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok8 (by rfl) (by rfl))⟩,
  ⟨2813, .support (SupportBatch4.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok8 (by rfl) (by rfl))⟩,
  ⟨2816, .support (SupportBatch4.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok9 (by rfl) (by rfl))⟩,
  ⟨2818, .support (SupportBatch4.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok9 (by rfl) (by rfl))⟩,
  ⟨2824, .support (SupportBatch4.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok9 (by rfl) (by rfl))⟩,
  ⟨2826, .support (SupportBatch4.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok9 (by rfl) (by rfl))⟩,
  ⟨2827, .support (SupportBatch4.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok10 (by rfl) (by rfl))⟩,
  ⟨2829, .positive (stress1Chunk_sound StressBatch0.ok8 2829 (by decide))⟩,
  ⟨2830, .support (SupportBatch4.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok10 (by rfl) (by rfl))⟩,
  ⟨2831, .positive (stress1Chunk_sound StressBatch0.ok8 2831 (by decide))⟩,
  ⟨2832, .support (SupportBatch4.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok10 (by rfl) (by rfl))⟩,
  ⟨2834, .support (SupportBatch4.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block35.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block35.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes35
