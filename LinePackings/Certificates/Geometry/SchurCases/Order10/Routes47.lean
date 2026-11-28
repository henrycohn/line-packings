module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block47
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch5

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes47
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨3907, .support (SupportBatch5.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok26 (by rfl) (by rfl))⟩,
  ⟨3908, .positive (stress1Chunk_sound StressBatch0.ok10 3908 (by decide))⟩,
  ⟨3909, .support (SupportBatch5.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok27 (by rfl) (by rfl))⟩,
  ⟨3912, .support (SupportBatch5.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok27 (by rfl) (by rfl))⟩,
  ⟨3917, .support (SupportBatch5.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok27 (by rfl) (by rfl))⟩,
  ⟨3919, .support (SupportBatch5.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok27 (by rfl) (by rfl))⟩,
  ⟨3921, .support (SupportBatch5.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok28 (by rfl) (by rfl))⟩,
  ⟨3924, .support (SupportBatch5.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok28 (by rfl) (by rfl))⟩,
  ⟨3925, .support (SupportBatch5.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok28 (by rfl) (by rfl))⟩,
  ⟨3927, .positive (stress1Chunk_sound StressBatch0.ok10 3927 (by decide))⟩,
  ⟨3928, .support (SupportBatch5.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok28 (by rfl) (by rfl))⟩,
  ⟨3929, .support (SupportBatch5.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok29 (by rfl) (by rfl))⟩,
  ⟨3930, .positive (stress1Chunk_sound StressBatch0.ok10 3930 (by decide))⟩,
  ⟨3931, .support (SupportBatch5.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok29 (by rfl) (by rfl))⟩,
  ⟨3932, .support (SupportBatch5.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok29 (by rfl) (by rfl))⟩,
  ⟨3935, .support (SupportBatch5.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok30 (by rfl) (by rfl))⟩,
  ⟨3936, .support (SupportBatch5.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok30 (by rfl) (by rfl))⟩,
  ⟨3937, .support (SupportBatch5.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok30 (by rfl) (by rfl))⟩,
  ⟨3938, .support (SupportBatch5.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok30 (by rfl) (by rfl))⟩,
  ⟨3940, .support (SupportBatch5.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok31 (by rfl) (by rfl))⟩,
  ⟨3941, .positive (stress1Chunk_sound StressBatch0.ok11 3941 (by decide))⟩]

theorem accepted : ∀ r ∈ Block47.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block47.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes47
