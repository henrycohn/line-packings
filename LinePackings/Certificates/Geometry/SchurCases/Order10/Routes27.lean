module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block27
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch3

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes27
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨2441, .support (SupportBatch3.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok11 (by rfl) (by rfl))⟩,
  ⟨2442, .support (SupportBatch3.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok11 (by rfl) (by rfl))⟩,
  ⟨2443, .support (SupportBatch3.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok11 (by rfl) (by rfl))⟩,
  ⟨2446, .support (SupportBatch3.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok11 (by rfl) (by rfl))⟩,
  ⟨2448, .support (SupportBatch3.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok12 (by rfl) (by rfl))⟩,
  ⟨2451, .support (SupportBatch3.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok12 (by rfl) (by rfl))⟩,
  ⟨2454, .support (SupportBatch3.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok13 (by rfl) (by rfl))⟩,
  ⟨2455, .support (SupportBatch3.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok13 (by rfl) (by rfl))⟩,
  ⟨2458, .support (SupportBatch3.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok13 (by rfl) (by rfl))⟩,
  ⟨2459, .support (SupportBatch3.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok13 (by rfl) (by rfl))⟩,
  ⟨2460, .support (SupportBatch3.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok14 (by rfl) (by rfl))⟩,
  ⟨2461, .support (SupportBatch3.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok14 (by rfl) (by rfl))⟩,
  ⟨2465, .support (SupportBatch3.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok15 (by rfl) (by rfl))⟩,
  ⟨2467, .positive (stress1Chunk_sound StressBatch0.ok7 2467 (by decide))⟩,
  ⟨2468, .support (SupportBatch3.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok15 (by rfl) (by rfl))⟩,
  ⟨2469, .support (SupportBatch3.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok15 (by rfl) (by rfl))⟩,
  ⟨2470, .support (SupportBatch3.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok15 (by rfl) (by rfl))⟩,
  ⟨2471, .support (SupportBatch3.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok16 (by rfl) (by rfl))⟩,
  ⟨2477, .support (SupportBatch3.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok16 (by rfl) (by rfl))⟩,
  ⟨2479, .support (SupportBatch3.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok16 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block27.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block27.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes27
