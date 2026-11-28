module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block126
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch39

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes126
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨17375, .support (SupportBatch39.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok3 (by rfl) (by rfl))⟩,
  ⟨17376, .support (SupportBatch39.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok4 (by rfl) (by rfl))⟩,
  ⟨17378, .support (SupportBatch39.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok4 (by rfl) (by rfl))⟩,
  ⟨17379, .support (SupportBatch39.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok4 (by rfl) (by rfl))⟩,
  ⟨17380, .support (SupportBatch39.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok4 (by rfl) (by rfl))⟩,
  ⟨17382, .support (SupportBatch39.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok5 (by rfl) (by rfl))⟩,
  ⟨17383, .support (SupportBatch39.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok5 (by rfl) (by rfl))⟩,
  ⟨17385, .positive (stress1Chunk_sound StressBatch2.ok5 17385 (by decide))⟩,
  ⟨17386, .support (SupportBatch39.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok5 (by rfl) (by rfl))⟩,
  ⟨17387, .support (SupportBatch39.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok5 (by rfl) (by rfl))⟩,
  ⟨17388, .positive (stress1Chunk_sound StressBatch2.ok5 17388 (by decide))⟩,
  ⟨17389, .support (SupportBatch39.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok6 (by rfl) (by rfl))⟩,
  ⟨17390, .support (SupportBatch39.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok6 (by rfl) (by rfl))⟩,
  ⟨17391, .support (SupportBatch39.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok6 (by rfl) (by rfl))⟩,
  ⟨17392, .support (SupportBatch39.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok6 (by rfl) (by rfl))⟩,
  ⟨17393, .support (SupportBatch39.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok7 (by rfl) (by rfl))⟩,
  ⟨17395, .support (SupportBatch39.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok7 (by rfl) (by rfl))⟩,
  ⟨17396, .support (SupportBatch39.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok7 (by rfl) (by rfl))⟩,
  ⟨17397, .support (SupportBatch39.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok7 (by rfl) (by rfl))⟩,
  ⟨17398, .positive (stress1Chunk_sound StressBatch2.ok5 17398 (by decide))⟩,
  ⟨17399, .positive (stress1Chunk_sound StressBatch2.ok5 17399 (by decide))⟩,
  ⟨17400, .support (SupportBatch39.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok8 (by rfl) (by rfl))⟩,
  ⟨17401, .support (SupportBatch39.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok8 (by rfl) (by rfl))⟩,
  ⟨17402, .positive (stress1Chunk_sound StressBatch2.ok5 17402 (by decide))⟩,
  ⟨17403, .support (SupportBatch39.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok8 (by rfl) (by rfl))⟩,
  ⟨17404, .support (SupportBatch39.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok8 (by rfl) (by rfl))⟩,
  ⟨17405, .support (SupportBatch39.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok9 (by rfl) (by rfl))⟩,
  ⟨17406, .support (SupportBatch39.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok9 (by rfl) (by rfl))⟩,
  ⟨17407, .support (SupportBatch39.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok9 (by rfl) (by rfl))⟩,
  ⟨17408, .support (SupportBatch39.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok9 (by rfl) (by rfl))⟩,
  ⟨17409, .positive (stress1Chunk_sound StressBatch2.ok5 17409 (by decide))⟩,
  ⟨17410, .support (SupportBatch39.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok10 (by rfl) (by rfl))⟩,
  ⟨17411, .support (SupportBatch39.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok10 (by rfl) (by rfl))⟩,
  ⟨17412, .support (SupportBatch39.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok10 (by rfl) (by rfl))⟩,
  ⟨17413, .support (SupportBatch39.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok10 (by rfl) (by rfl))⟩,
  ⟨17414, .support (SupportBatch39.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok11 (by rfl) (by rfl))⟩,
  ⟨17415, .support (SupportBatch39.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok11 (by rfl) (by rfl))⟩,
  ⟨17416, .support (SupportBatch39.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok11 (by rfl) (by rfl))⟩,
  ⟨17417, .support (SupportBatch39.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok11 (by rfl) (by rfl))⟩,
  ⟨17418, .support (SupportBatch39.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok12 (by rfl) (by rfl))⟩,
  ⟨17419, .support (SupportBatch39.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok12 (by rfl) (by rfl))⟩,
  ⟨17420, .support (SupportBatch39.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok12 (by rfl) (by rfl))⟩,
  ⟨17421, .support (SupportBatch39.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok12 (by rfl) (by rfl))⟩,
  ⟨17422, .support (SupportBatch39.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok13 (by rfl) (by rfl))⟩,
  ⟨17424, .support (SupportBatch39.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok13 (by rfl) (by rfl))⟩,
  ⟨17426, .support (SupportBatch39.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok13 (by rfl) (by rfl))⟩,
  ⟨17427, .support (SupportBatch39.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok13 (by rfl) (by rfl))⟩,
  ⟨17428, .support (SupportBatch39.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok14 (by rfl) (by rfl))⟩,
  ⟨17430, .support (SupportBatch39.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok14 (by rfl) (by rfl))⟩,
  ⟨17431, .support (SupportBatch39.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok14 (by rfl) (by rfl))⟩,
  ⟨17432, .positive (stress1Chunk_sound StressBatch2.ok5 17432 (by decide))⟩,
  ⟨17433, .support (SupportBatch39.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok14 (by rfl) (by rfl))⟩,
  ⟨17434, .support (SupportBatch39.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok15 (by rfl) (by rfl))⟩,
  ⟨17435, .support (SupportBatch39.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok15 (by rfl) (by rfl))⟩,
  ⟨17436, .support (SupportBatch39.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok15 (by rfl) (by rfl))⟩,
  ⟨17437, .support (SupportBatch39.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok15 (by rfl) (by rfl))⟩,
  ⟨17438, .support (SupportBatch39.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok16 (by rfl) (by rfl))⟩,
  ⟨17439, .support (SupportBatch39.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok16 (by rfl) (by rfl))⟩,
  ⟨17440, .support (SupportBatch39.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok16 (by rfl) (by rfl))⟩,
  ⟨17441, .support (SupportBatch39.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok16 (by rfl) (by rfl))⟩,
  ⟨17444, .support (SupportBatch39.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok17 (by rfl) (by rfl))⟩,
  ⟨17445, .support (SupportBatch39.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok17 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block126.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block126.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes126
