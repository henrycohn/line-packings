module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block7
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch0

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes7
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨507, .support (SupportBatch0.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok42 (by rfl) (by rfl))⟩,
  ⟨508, .support (SupportBatch0.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok42 (by rfl) (by rfl))⟩,
  ⟨509, .positive (stress1Chunk_sound StressBatch0.ok3 509 (by decide))⟩,
  ⟨510, .support (SupportBatch0.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok42 (by rfl) (by rfl))⟩,
  ⟨511, .positive (stress1Chunk_sound StressBatch0.ok3 511 (by decide))⟩,
  ⟨512, .support (SupportBatch0.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok42 (by rfl) (by rfl))⟩,
  ⟨513, .support (SupportBatch0.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok43 (by rfl) (by rfl))⟩,
  ⟨514, .positive (stress1Chunk_sound StressBatch0.ok3 514 (by decide))⟩,
  ⟨515, .positive (stress1Chunk_sound StressBatch0.ok3 515 (by decide))⟩,
  ⟨516, .support (SupportBatch0.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok43 (by rfl) (by rfl))⟩,
  ⟨517, .support (SupportBatch0.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok43 (by rfl) (by rfl))⟩,
  ⟨518, .positive (stress1Chunk_sound StressBatch0.ok3 518 (by decide))⟩,
  ⟨520, .positive (stress1Chunk_sound StressBatch0.ok3 520 (by decide))⟩,
  ⟨521, .positive (stress1Chunk_sound StressBatch0.ok3 521 (by decide))⟩,
  ⟨522, .support (SupportBatch0.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok43 (by rfl) (by rfl))⟩,
  ⟨523, .positive (stress1Chunk_sound StressBatch0.ok3 523 (by decide))⟩,
  ⟨524, .support (SupportBatch0.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok44 (by rfl) (by rfl))⟩,
  ⟨525, .support (SupportBatch0.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok44 (by rfl) (by rfl))⟩,
  ⟨526, .support (SupportBatch0.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok44 (by rfl) (by rfl))⟩,
  ⟨527, .support (SupportBatch0.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok44 (by rfl) (by rfl))⟩,
  ⟨529, .support (SupportBatch0.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok45 (by rfl) (by rfl))⟩,
  ⟨530, .support (SupportBatch0.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok45 (by rfl) (by rfl))⟩,
  ⟨531, .support (SupportBatch0.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok45 (by rfl) (by rfl))⟩,
  ⟨532, .positive (stress1Chunk_sound StressBatch0.ok3 532 (by decide))⟩,
  ⟨533, .support (SupportBatch0.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok45 (by rfl) (by rfl))⟩,
  ⟨534, .support (SupportBatch0.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok46 (by rfl) (by rfl))⟩,
  ⟨535, .support (SupportBatch0.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok46 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block7.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block7.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes7
