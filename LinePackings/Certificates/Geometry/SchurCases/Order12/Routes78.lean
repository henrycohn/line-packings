module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block78
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch18
public import LinePackings.Certificates.Cases.Order12.SupportBatch19

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes78
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5363, .support (SupportBatch18.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok47 (by rfl) (by rfl))⟩,
  ⟨5364, .support (SupportBatch18.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok47 (by rfl) (by rfl))⟩,
  ⟨5365, .support (SupportBatch18.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok48 (by rfl) (by rfl))⟩,
  ⟨5366, .support (SupportBatch18.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok48 (by rfl) (by rfl))⟩,
  ⟨5367, .support (SupportBatch18.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok48 (by rfl) (by rfl))⟩,
  ⟨5368, .support (SupportBatch18.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok48 (by rfl) (by rfl))⟩,
  ⟨5369, .support (SupportBatch18.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok49 (by rfl) (by rfl))⟩,
  ⟨5371, .positive (stress1Chunk_sound StressBatch1.ok7 5371 (by decide))⟩,
  ⟨5372, .positive (stress1Chunk_sound StressBatch1.ok7 5372 (by decide))⟩,
  ⟨5373, .positive (stress1Chunk_sound StressBatch1.ok7 5373 (by decide))⟩,
  ⟨5374, .support (SupportBatch18.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok49 (by rfl) (by rfl))⟩,
  ⟨5376, .support (SupportBatch19.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok0 (by rfl) (by rfl))⟩,
  ⟨5377, .support (SupportBatch19.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok0 (by rfl) (by rfl))⟩,
  ⟨5378, .support (SupportBatch19.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok0 (by rfl) (by rfl))⟩,
  ⟨5379, .support (SupportBatch19.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok0 (by rfl) (by rfl))⟩,
  ⟨5380, .support (SupportBatch19.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok1 (by rfl) (by rfl))⟩,
  ⟨5384, .support (SupportBatch19.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok2 (by rfl) (by rfl))⟩,
  ⟨5385, .support (SupportBatch19.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok2 (by rfl) (by rfl))⟩,
  ⟨5386, .support (SupportBatch19.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok2 (by rfl) (by rfl))⟩,
  ⟨5387, .support (SupportBatch19.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok2 (by rfl) (by rfl))⟩,
  ⟨5388, .support (SupportBatch19.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok3 (by rfl) (by rfl))⟩,
  ⟨5389, .support (SupportBatch19.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok3 (by rfl) (by rfl))⟩,
  ⟨5391, .positive (stress1Chunk_sound StressBatch1.ok7 5391 (by decide))⟩,
  ⟨5393, .support (SupportBatch19.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok4 (by rfl) (by rfl))⟩,
  ⟨5396, .support (SupportBatch19.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok4 (by rfl) (by rfl))⟩,
  ⟨5397, .support (SupportBatch19.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok5 (by rfl) (by rfl))⟩,
  ⟨5398, .support (SupportBatch19.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok5 (by rfl) (by rfl))⟩,
  ⟨5399, .support (SupportBatch19.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok5 (by rfl) (by rfl))⟩,
  ⟨5400, .support (SupportBatch19.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok5 (by rfl) (by rfl))⟩,
  ⟨5401, .support (SupportBatch19.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok6 (by rfl) (by rfl))⟩,
  ⟨5402, .support (SupportBatch19.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok6 (by rfl) (by rfl))⟩,
  ⟨5403, .support (SupportBatch19.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok6 (by rfl) (by rfl))⟩,
  ⟨5404, .support (SupportBatch19.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok6 (by rfl) (by rfl))⟩,
  ⟨5405, .support (SupportBatch19.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok7 (by rfl) (by rfl))⟩,
  ⟨5406, .positive (stress1Chunk_sound StressBatch1.ok7 5406 (by decide))⟩,
  ⟨5407, .support (SupportBatch19.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok7 (by rfl) (by rfl))⟩,
  ⟨5408, .positive (stress1Chunk_sound StressBatch1.ok7 5408 (by decide))⟩,
  ⟨5409, .positive (stress1Chunk_sound StressBatch1.ok7 5409 (by decide))⟩,
  ⟨5410, .support (SupportBatch19.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok7 (by rfl) (by rfl))⟩,
  ⟨5411, .positive (stress1Chunk_sound StressBatch1.ok7 5411 (by decide))⟩,
  ⟨5412, .positive (stress1Chunk_sound StressBatch1.ok7 5412 (by decide))⟩,
  ⟨5413, .support (SupportBatch19.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok7 (by rfl) (by rfl))⟩,
  ⟨5414, .support (SupportBatch19.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok8 (by rfl) (by rfl))⟩,
  ⟨5415, .support (SupportBatch19.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok8 (by rfl) (by rfl))⟩,
  ⟨5416, .support (SupportBatch19.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok8 (by rfl) (by rfl))⟩,
  ⟨5417, .support (SupportBatch19.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok8 (by rfl) (by rfl))⟩,
  ⟨5418, .support (SupportBatch19.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok9 (by rfl) (by rfl))⟩,
  ⟨5419, .support (SupportBatch19.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok9 (by rfl) (by rfl))⟩,
  ⟨5420, .support (SupportBatch19.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok9 (by rfl) (by rfl))⟩,
  ⟨5421, .support (SupportBatch19.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok9 (by rfl) (by rfl))⟩,
  ⟨5422, .support (SupportBatch19.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok10 (by rfl) (by rfl))⟩,
  ⟨5423, .support (SupportBatch19.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok10 (by rfl) (by rfl))⟩,
  ⟨5424, .support (SupportBatch19.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok10 (by rfl) (by rfl))⟩,
  ⟨5425, .support (SupportBatch19.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok10 (by rfl) (by rfl))⟩,
  ⟨5426, .support (SupportBatch19.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok11 (by rfl) (by rfl))⟩,
  ⟨5427, .support (SupportBatch19.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok11 (by rfl) (by rfl))⟩,
  ⟨5428, .support (SupportBatch19.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok11 (by rfl) (by rfl))⟩,
  ⟨5429, .support (SupportBatch19.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok11 (by rfl) (by rfl))⟩,
  ⟨5430, .support (SupportBatch19.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok12 (by rfl) (by rfl))⟩,
  ⟨5431, .support (SupportBatch19.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok12 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block78.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block78.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes78
