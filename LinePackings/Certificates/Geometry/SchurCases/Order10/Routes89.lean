module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block89
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.StressBatch1
public import LinePackings.Certificates.Cases.Order10.SupportBatch10
public import LinePackings.Certificates.Cases.Order10.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes89
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨12144, .support (SupportBatch9.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok47 (by rfl) (by rfl))⟩,
  ⟨12173, .support (SupportBatch9.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok47 (by rfl) (by rfl))⟩,
  ⟨12426, .positive (stress1Chunk_sound StressBatch0.ok13 12426 (by decide))⟩,
  ⟨12429, .positive (stress1Chunk_sound StressBatch0.ok13 12429 (by decide))⟩,
  ⟨12435, .positive (stress1Chunk_sound StressBatch0.ok13 12435 (by decide))⟩,
  ⟨12438, .positive (stress1Chunk_sound StressBatch0.ok14 12438 (by decide))⟩,
  ⟨12439, .positive (stress1Chunk_sound StressBatch0.ok14 12439 (by decide))⟩,
  ⟨12443, .support (SupportBatch9.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok48 (by rfl) (by rfl))⟩,
  ⟨12448, .support (SupportBatch9.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok49 (by rfl) (by rfl))⟩,
  ⟨12449, .positive (stress1Chunk_sound StressBatch0.ok14 12449 (by decide))⟩,
  ⟨12450, .support (SupportBatch9.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok49 (by rfl) (by rfl))⟩,
  ⟨12451, .support (SupportBatch9.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok49 (by rfl) (by rfl))⟩,
  ⟨12452, .support (SupportBatch9.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok49 (by rfl) (by rfl))⟩,
  ⟨12453, .positive (stress1Chunk_sound StressBatch0.ok14 12453 (by decide))⟩,
  ⟨12455, .support (SupportBatch10.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok0 (by rfl) (by rfl))⟩,
  ⟨12456, .positive (stress1Chunk_sound StressBatch0.ok14 12456 (by decide))⟩,
  ⟨12458, .support (SupportBatch10.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok0 (by rfl) (by rfl))⟩,
  ⟨12459, .positive (stress1Chunk_sound StressBatch0.ok14 12459 (by decide))⟩,
  ⟨12462, .support (SupportBatch10.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok0 (by rfl) (by rfl))⟩,
  ⟨12463, .positive (stress1Chunk_sound StressBatch0.ok14 12463 (by decide))⟩,
  ⟨12465, .positive (stress1Chunk_sound StressBatch0.ok14 12465 (by decide))⟩,
  ⟨12472, .support (SupportBatch10.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok0 (by rfl) (by rfl))⟩,
  ⟨12480, .support (SupportBatch10.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok1 (by rfl) (by rfl))⟩,
  ⟨12481, .support (SupportBatch10.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok1 (by rfl) (by rfl))⟩,
  ⟨12490, .support (SupportBatch10.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok1 (by rfl) (by rfl))⟩,
  ⟨12501, .positive (stress1Chunk_sound StressBatch0.ok14 12501 (by decide))⟩,
  ⟨12504, .positive (stress1Chunk_sound StressBatch0.ok14 12504 (by decide))⟩,
  ⟨12511, .support (SupportBatch10.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok2 (by rfl) (by rfl))⟩,
  ⟨12512, .positive (stress1Chunk_sound StressBatch0.ok14 12512 (by decide))⟩,
  ⟨12514, .support (SupportBatch10.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok2 (by rfl) (by rfl))⟩,
  ⟨12522, .positive (stress1Chunk_sound StressBatch0.ok14 12522 (by decide))⟩,
  ⟨12524, .positive (stress1Chunk_sound StressBatch0.ok14 12524 (by decide))⟩,
  ⟨12526, .support (SupportBatch10.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok2 (by rfl) (by rfl))⟩,
  ⟨12527, .positive (stress1Chunk_sound StressBatch0.ok14 12527 (by decide))⟩,
  ⟨12528, .positive (stress1Chunk_sound StressBatch0.ok14 12528 (by decide))⟩,
  ⟨12529, .positive (stress1Chunk_sound StressBatch1.ok0 12529 (by decide))⟩,
  ⟨12537, .support (SupportBatch10.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok3 (by rfl) (by rfl))⟩,
  ⟨12538, .support (SupportBatch10.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok3 (by rfl) (by rfl))⟩,
  ⟨12539, .support (SupportBatch10.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok4 (by rfl) (by rfl))⟩,
  ⟨12540, .support (SupportBatch10.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok4 (by rfl) (by rfl))⟩,
  ⟨12541, .positive (stress1Chunk_sound StressBatch1.ok0 12541 (by decide))⟩,
  ⟨12543, .support (SupportBatch10.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok4 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block89.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block89.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes89
