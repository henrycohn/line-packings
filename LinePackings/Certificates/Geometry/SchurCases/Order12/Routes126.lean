module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block126
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch30

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes126
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨8548, .support (SupportBatch30.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok11 (by rfl) (by rfl))⟩,
  ⟨8549, .support (SupportBatch30.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok11 (by rfl) (by rfl))⟩,
  ⟨8550, .support (SupportBatch30.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok11 (by rfl) (by rfl))⟩,
  ⟨8551, .support (SupportBatch30.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok11 (by rfl) (by rfl))⟩,
  ⟨8552, .support (SupportBatch30.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok12 (by rfl) (by rfl))⟩,
  ⟨8553, .positive (stress1Chunk_sound StressBatch2.ok4 8553 (by decide))⟩,
  ⟨8554, .support (SupportBatch30.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok12 (by rfl) (by rfl))⟩,
  ⟨8555, .support (SupportBatch30.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok12 (by rfl) (by rfl))⟩,
  ⟨8556, .support (SupportBatch30.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok12 (by rfl) (by rfl))⟩,
  ⟨8557, .support (SupportBatch30.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok13 (by rfl) (by rfl))⟩,
  ⟨8558, .support (SupportBatch30.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok13 (by rfl) (by rfl))⟩,
  ⟨8559, .support (SupportBatch30.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok13 (by rfl) (by rfl))⟩,
  ⟨8560, .support (SupportBatch30.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok13 (by rfl) (by rfl))⟩,
  ⟨8561, .support (SupportBatch30.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok14 (by rfl) (by rfl))⟩,
  ⟨8562, .support (SupportBatch30.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok14 (by rfl) (by rfl))⟩,
  ⟨8564, .support (SupportBatch30.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok14 (by rfl) (by rfl))⟩,
  ⟨8565, .support (SupportBatch30.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok14 (by rfl) (by rfl))⟩,
  ⟨8566, .support (SupportBatch30.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok15 (by rfl) (by rfl))⟩,
  ⟨8567, .support (SupportBatch30.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok15 (by rfl) (by rfl))⟩,
  ⟨8568, .positive (stress1Chunk_sound StressBatch2.ok4 8568 (by decide))⟩,
  ⟨8569, .support (SupportBatch30.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok15 (by rfl) (by rfl))⟩,
  ⟨8570, .support (SupportBatch30.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok15 (by rfl) (by rfl))⟩,
  ⟨8571, .support (SupportBatch30.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok16 (by rfl) (by rfl))⟩,
  ⟨8572, .support (SupportBatch30.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok16 (by rfl) (by rfl))⟩,
  ⟨8573, .support (SupportBatch30.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok16 (by rfl) (by rfl))⟩,
  ⟨8574, .support (SupportBatch30.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok16 (by rfl) (by rfl))⟩,
  ⟨8575, .support (SupportBatch30.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok17 (by rfl) (by rfl))⟩,
  ⟨8576, .support (SupportBatch30.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok17 (by rfl) (by rfl))⟩,
  ⟨8577, .support (SupportBatch30.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok17 (by rfl) (by rfl))⟩,
  ⟨8578, .support (SupportBatch30.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok17 (by rfl) (by rfl))⟩,
  ⟨8579, .positive (stress1Chunk_sound StressBatch2.ok4 8579 (by decide))⟩,
  ⟨8580, .support (SupportBatch30.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok18 (by rfl) (by rfl))⟩,
  ⟨8581, .support (SupportBatch30.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok18 (by rfl) (by rfl))⟩,
  ⟨8582, .support (SupportBatch30.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok18 (by rfl) (by rfl))⟩,
  ⟨8583, .support (SupportBatch30.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok18 (by rfl) (by rfl))⟩,
  ⟨8584, .support (SupportBatch30.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok19 (by rfl) (by rfl))⟩,
  ⟨8585, .support (SupportBatch30.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok19 (by rfl) (by rfl))⟩,
  ⟨8586, .support (SupportBatch30.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok19 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block126.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block126.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes126
