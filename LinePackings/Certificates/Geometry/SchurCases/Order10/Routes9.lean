module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block9
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch1

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes9
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨581, .support (SupportBatch1.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok2 (by rfl) (by rfl))⟩,
  ⟨582, .support (SupportBatch1.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok2 (by rfl) (by rfl))⟩,
  ⟨587, .support (SupportBatch1.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok3 (by rfl) (by rfl))⟩,
  ⟨591, .support (SupportBatch1.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok3 (by rfl) (by rfl))⟩,
  ⟨593, .support (SupportBatch1.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok3 (by rfl) (by rfl))⟩,
  ⟨597, .support (SupportBatch1.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok3 (by rfl) (by rfl))⟩,
  ⟨600, .positive (stress1Chunk_sound StressBatch0.ok3 600 (by decide))⟩,
  ⟨601, .support (SupportBatch1.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok4 (by rfl) (by rfl))⟩,
  ⟨602, .support (SupportBatch1.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok4 (by rfl) (by rfl))⟩,
  ⟨604, .support (SupportBatch1.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok4 (by rfl) (by rfl))⟩,
  ⟨605, .positive (stress1Chunk_sound StressBatch0.ok3 605 (by decide))⟩,
  ⟨606, .support (SupportBatch1.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok5 (by rfl) (by rfl))⟩,
  ⟨607, .support (SupportBatch1.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok5 (by rfl) (by rfl))⟩,
  ⟨608, .support (SupportBatch1.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok5 (by rfl) (by rfl))⟩,
  ⟨610, .support (SupportBatch1.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok5 (by rfl) (by rfl))⟩,
  ⟨611, .positive (stress1Chunk_sound StressBatch0.ok3 611 (by decide))⟩,
  ⟨612, .support (SupportBatch1.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok6 (by rfl) (by rfl))⟩,
  ⟨613, .support (SupportBatch1.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok6 (by rfl) (by rfl))⟩,
  ⟨617, .support (SupportBatch1.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok6 (by rfl) (by rfl))⟩,
  ⟨618, .support (SupportBatch1.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok6 (by rfl) (by rfl))⟩,
  ⟨621, .support (SupportBatch1.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block9.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block9.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes9
