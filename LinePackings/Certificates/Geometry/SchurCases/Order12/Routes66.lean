module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block66
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch16

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes66
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨4658, .support (SupportBatch16.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok4 (by rfl) (by rfl))⟩,
  ⟨4659, .support (SupportBatch16.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok4 (by rfl) (by rfl))⟩,
  ⟨4663, .support (SupportBatch16.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok4 (by rfl) (by rfl))⟩,
  ⟨4664, .support (SupportBatch16.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok5 (by rfl) (by rfl))⟩,
  ⟨4665, .support (SupportBatch16.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok5 (by rfl) (by rfl))⟩,
  ⟨4666, .positive (stress1Chunk_sound StressBatch1.ok3 4666 (by decide))⟩,
  ⟨4667, .positive (stress1Chunk_sound StressBatch1.ok3 4667 (by decide))⟩,
  ⟨4668, .support (SupportBatch16.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok5 (by rfl) (by rfl))⟩,
  ⟨4669, .support (SupportBatch16.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok5 (by rfl) (by rfl))⟩,
  ⟨4670, .support (SupportBatch16.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok6 (by rfl) (by rfl))⟩,
  ⟨4671, .support (SupportBatch16.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok6 (by rfl) (by rfl))⟩,
  ⟨4672, .support (SupportBatch16.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok6 (by rfl) (by rfl))⟩,
  ⟨4673, .support (SupportBatch16.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok6 (by rfl) (by rfl))⟩,
  ⟨4674, .support (SupportBatch16.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok7 (by rfl) (by rfl))⟩,
  ⟨4675, .support (SupportBatch16.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok7 (by rfl) (by rfl))⟩,
  ⟨4676, .support (SupportBatch16.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok7 (by rfl) (by rfl))⟩,
  ⟨4677, .support (SupportBatch16.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok7 (by rfl) (by rfl))⟩,
  ⟨4678, .support (SupportBatch16.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok8 (by rfl) (by rfl))⟩,
  ⟨4679, .support (SupportBatch16.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok8 (by rfl) (by rfl))⟩,
  ⟨4680, .support (SupportBatch16.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok8 (by rfl) (by rfl))⟩,
  ⟨4681, .support (SupportBatch16.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok8 (by rfl) (by rfl))⟩,
  ⟨4682, .support (SupportBatch16.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok9 (by rfl) (by rfl))⟩,
  ⟨4683, .support (SupportBatch16.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok9 (by rfl) (by rfl))⟩,
  ⟨4684, .support (SupportBatch16.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok9 (by rfl) (by rfl))⟩,
  ⟨4685, .support (SupportBatch16.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok9 (by rfl) (by rfl))⟩,
  ⟨4686, .support (SupportBatch16.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok10 (by rfl) (by rfl))⟩,
  ⟨4687, .support (SupportBatch16.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok10 (by rfl) (by rfl))⟩,
  ⟨4690, .support (SupportBatch16.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok10 (by rfl) (by rfl))⟩,
  ⟨4691, .support (SupportBatch16.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok10 (by rfl) (by rfl))⟩,
  ⟨4692, .support (SupportBatch16.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok11 (by rfl) (by rfl))⟩,
  ⟨4695, .positive (stress1Chunk_sound StressBatch1.ok3 4695 (by decide))⟩,
  ⟨4696, .support (SupportBatch16.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok11 (by rfl) (by rfl))⟩,
  ⟨4697, .support (SupportBatch16.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok11 (by rfl) (by rfl))⟩,
  ⟨4698, .positive (stress1Chunk_sound StressBatch1.ok3 4698 (by decide))⟩,
  ⟨4699, .support (SupportBatch16.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok11 (by rfl) (by rfl))⟩,
  ⟨4700, .support (SupportBatch16.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok12 (by rfl) (by rfl))⟩,
  ⟨4701, .support (SupportBatch16.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok12 (by rfl) (by rfl))⟩,
  ⟨4702, .support (SupportBatch16.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok12 (by rfl) (by rfl))⟩,
  ⟨4703, .support (SupportBatch16.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok12 (by rfl) (by rfl))⟩,
  ⟨4704, .support (SupportBatch16.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok13 (by rfl) (by rfl))⟩,
  ⟨4705, .support (SupportBatch16.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok13 (by rfl) (by rfl))⟩,
  ⟨4706, .support (SupportBatch16.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok13 (by rfl) (by rfl))⟩,
  ⟨4707, .support (SupportBatch16.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok13 (by rfl) (by rfl))⟩,
  ⟨4708, .support (SupportBatch16.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok14 (by rfl) (by rfl))⟩,
  ⟨4709, .support (SupportBatch16.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok14 (by rfl) (by rfl))⟩,
  ⟨4710, .support (SupportBatch16.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok14 (by rfl) (by rfl))⟩,
  ⟨4711, .support (SupportBatch16.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok14 (by rfl) (by rfl))⟩,
  ⟨4713, .support (SupportBatch16.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok15 (by rfl) (by rfl))⟩,
  ⟨4714, .positive (stress1Chunk_sound StressBatch1.ok3 4714 (by decide))⟩,
  ⟨4715, .positive (stress1Chunk_sound StressBatch1.ok3 4715 (by decide))⟩,
  ⟨4716, .positive (stress1Chunk_sound StressBatch1.ok3 4716 (by decide))⟩,
  ⟨4717, .support (SupportBatch16.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok15 (by rfl) (by rfl))⟩,
  ⟨4718, .support (SupportBatch16.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok15 (by rfl) (by rfl))⟩,
  ⟨4719, .positive (stress1Chunk_sound StressBatch1.ok3 4719 (by decide))⟩,
  ⟨4720, .support (SupportBatch16.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok15 (by rfl) (by rfl))⟩,
  ⟨4721, .support (SupportBatch16.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok16 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block66.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block66.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes66
