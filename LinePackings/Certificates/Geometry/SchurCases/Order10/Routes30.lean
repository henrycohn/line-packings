module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block30
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch3

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes30
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨2605, .support (SupportBatch3.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok30 (by rfl) (by rfl))⟩,
  ⟨2611, .support (SupportBatch3.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok30 (by rfl) (by rfl))⟩,
  ⟨2613, .support (SupportBatch3.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok30 (by rfl) (by rfl))⟩,
  ⟨2614, .positive (stress1Chunk_sound StressBatch0.ok7 2614 (by decide))⟩,
  ⟨2615, .support (SupportBatch3.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok30 (by rfl) (by rfl))⟩,
  ⟨2617, .support (SupportBatch3.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok31 (by rfl) (by rfl))⟩,
  ⟨2618, .support (SupportBatch3.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok31 (by rfl) (by rfl))⟩,
  ⟨2619, .support (SupportBatch3.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok31 (by rfl) (by rfl))⟩,
  ⟨2622, .support (SupportBatch3.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok31 (by rfl) (by rfl))⟩,
  ⟨2624, .support (SupportBatch3.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok32 (by rfl) (by rfl))⟩,
  ⟨2625, .support (SupportBatch3.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok32 (by rfl) (by rfl))⟩,
  ⟨2631, .support (SupportBatch3.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok32 (by rfl) (by rfl))⟩,
  ⟨2636, .positive (stress1Chunk_sound StressBatch0.ok7 2636 (by decide))⟩,
  ⟨2637, .support (SupportBatch3.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok32 (by rfl) (by rfl))⟩,
  ⟨2640, .support (SupportBatch3.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok33 (by rfl) (by rfl))⟩,
  ⟨2644, .positive (stress1Chunk_sound StressBatch0.ok7 2644 (by decide))⟩,
  ⟨2645, .support (SupportBatch3.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok33 (by rfl) (by rfl))⟩,
  ⟨2646, .support (SupportBatch3.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok34 (by rfl) (by rfl))⟩,
  ⟨2649, .support (SupportBatch3.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok34 (by rfl) (by rfl))⟩,
  ⟨2654, .support (SupportBatch3.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok34 (by rfl) (by rfl))⟩,
  ⟨2658, .support (SupportBatch3.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok34 (by rfl) (by rfl))⟩,
  ⟨2659, .support (SupportBatch3.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok35 (by rfl) (by rfl))⟩,
  ⟨2660, .support (SupportBatch3.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block30.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block30.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes30
