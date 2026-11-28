module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block97
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch22
public import LinePackings.Certificates.Cases.Order12.SupportBatch23

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes97
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨6376, .support (SupportBatch22.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok48 (by rfl) (by rfl))⟩,
  ⟨6379, .support (SupportBatch22.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok49 (by rfl) (by rfl))⟩,
  ⟨6382, .support (SupportBatch22.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok49 (by rfl) (by rfl))⟩,
  ⟨6383, .support (SupportBatch22.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok49 (by rfl) (by rfl))⟩,
  ⟨6384, .support (SupportBatch23.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok0 (by rfl) (by rfl))⟩,
  ⟨6385, .support (SupportBatch23.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok0 (by rfl) (by rfl))⟩,
  ⟨6388, .support (SupportBatch23.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok1 (by rfl) (by rfl))⟩,
  ⟨6389, .support (SupportBatch23.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok1 (by rfl) (by rfl))⟩,
  ⟨6390, .support (SupportBatch23.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok1 (by rfl) (by rfl))⟩,
  ⟨6391, .support (SupportBatch23.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok1 (by rfl) (by rfl))⟩,
  ⟨6392, .support (SupportBatch23.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok2 (by rfl) (by rfl))⟩,
  ⟨6393, .positive (stress1Chunk_sound StressBatch1.ok10 6393 (by decide))⟩,
  ⟨6394, .support (SupportBatch23.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok2 (by rfl) (by rfl))⟩,
  ⟨6396, .positive (stress1Chunk_sound StressBatch1.ok10 6396 (by decide))⟩,
  ⟨6397, .support (SupportBatch23.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok2 (by rfl) (by rfl))⟩,
  ⟨6398, .support (SupportBatch23.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok2 (by rfl) (by rfl))⟩,
  ⟨6399, .support (SupportBatch23.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok3 (by rfl) (by rfl))⟩,
  ⟨6400, .support (SupportBatch23.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok3 (by rfl) (by rfl))⟩,
  ⟨6401, .positive (stress1Chunk_sound StressBatch1.ok10 6401 (by decide))⟩,
  ⟨6402, .support (SupportBatch23.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok3 (by rfl) (by rfl))⟩,
  ⟨6403, .support (SupportBatch23.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok3 (by rfl) (by rfl))⟩,
  ⟨6409, .support (SupportBatch23.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok4 (by rfl) (by rfl))⟩,
  ⟨6410, .support (SupportBatch23.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok4 (by rfl) (by rfl))⟩,
  ⟨6411, .support (SupportBatch23.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok4 (by rfl) (by rfl))⟩,
  ⟨6412, .support (SupportBatch23.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok4 (by rfl) (by rfl))⟩,
  ⟨6413, .support (SupportBatch23.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok5 (by rfl) (by rfl))⟩,
  ⟨6415, .support (SupportBatch23.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok5 (by rfl) (by rfl))⟩,
  ⟨6416, .positive (stress1Chunk_sound StressBatch1.ok10 6416 (by decide))⟩,
  ⟨6417, .support (SupportBatch23.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok5 (by rfl) (by rfl))⟩,
  ⟨6418, .support (SupportBatch23.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok5 (by rfl) (by rfl))⟩,
  ⟨6419, .support (SupportBatch23.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok6 (by rfl) (by rfl))⟩,
  ⟨6420, .support (SupportBatch23.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok6 (by rfl) (by rfl))⟩,
  ⟨6422, .support (SupportBatch23.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok6 (by rfl) (by rfl))⟩,
  ⟨6423, .support (SupportBatch23.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok6 (by rfl) (by rfl))⟩,
  ⟨6424, .support (SupportBatch23.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok7 (by rfl) (by rfl))⟩,
  ⟨6425, .positive (stress1Chunk_sound StressBatch1.ok10 6425 (by decide))⟩,
  ⟨6426, .support (SupportBatch23.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok7 (by rfl) (by rfl))⟩,
  ⟨6427, .support (SupportBatch23.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok7 (by rfl) (by rfl))⟩,
  ⟨6428, .support (SupportBatch23.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok7 (by rfl) (by rfl))⟩,
  ⟨6429, .support (SupportBatch23.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok8 (by rfl) (by rfl))⟩,
  ⟨6430, .support (SupportBatch23.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok8 (by rfl) (by rfl))⟩,
  ⟨6431, .support (SupportBatch23.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok8 (by rfl) (by rfl))⟩,
  ⟨6432, .support (SupportBatch23.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok8 (by rfl) (by rfl))⟩,
  ⟨6433, .support (SupportBatch23.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok9 (by rfl) (by rfl))⟩,
  ⟨6435, .support (SupportBatch23.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok9 (by rfl) (by rfl))⟩,
  ⟨6436, .support (SupportBatch23.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok9 (by rfl) (by rfl))⟩,
  ⟨6437, .support (SupportBatch23.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok9 (by rfl) (by rfl))⟩,
  ⟨6438, .support (SupportBatch23.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok10 (by rfl) (by rfl))⟩,
  ⟨6439, .support (SupportBatch23.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok10 (by rfl) (by rfl))⟩,
  ⟨6440, .support (SupportBatch23.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok10 (by rfl) (by rfl))⟩,
  ⟨6441, .support (SupportBatch23.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok10 (by rfl) (by rfl))⟩,
  ⟨6442, .support (SupportBatch23.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok11 (by rfl) (by rfl))⟩,
  ⟨6443, .support (SupportBatch23.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok11 (by rfl) (by rfl))⟩,
  ⟨6445, .support (SupportBatch23.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok11 (by rfl) (by rfl))⟩,
  ⟨6446, .positive (stress1Chunk_sound StressBatch1.ok10 6446 (by decide))⟩,
  ⟨6447, .support (SupportBatch23.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok11 (by rfl) (by rfl))⟩,
  ⟨6448, .support (SupportBatch23.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok12 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block97.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block97.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes97
