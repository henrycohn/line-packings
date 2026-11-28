module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block82
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch19
public import LinePackings.Certificates.Cases.Order12.SupportBatch20

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes82
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5593, .support (SupportBatch19.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok47 (by rfl) (by rfl))⟩,
  ⟨5594, .support (SupportBatch19.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok47 (by rfl) (by rfl))⟩,
  ⟨5595, .support (SupportBatch19.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok48 (by rfl) (by rfl))⟩,
  ⟨5596, .support (SupportBatch19.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok48 (by rfl) (by rfl))⟩,
  ⟨5597, .support (SupportBatch19.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok48 (by rfl) (by rfl))⟩,
  ⟨5598, .support (SupportBatch19.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok48 (by rfl) (by rfl))⟩,
  ⟨5599, .support (SupportBatch19.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok49 (by rfl) (by rfl))⟩,
  ⟨5600, .support (SupportBatch19.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok49 (by rfl) (by rfl))⟩,
  ⟨5601, .support (SupportBatch19.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok49 (by rfl) (by rfl))⟩,
  ⟨5602, .support (SupportBatch19.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok49 (by rfl) (by rfl))⟩,
  ⟨5603, .support (SupportBatch20.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok0 (by rfl) (by rfl))⟩,
  ⟨5604, .support (SupportBatch20.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok0 (by rfl) (by rfl))⟩,
  ⟨5605, .support (SupportBatch20.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok0 (by rfl) (by rfl))⟩,
  ⟨5606, .support (SupportBatch20.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok0 (by rfl) (by rfl))⟩,
  ⟨5607, .support (SupportBatch20.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok1 (by rfl) (by rfl))⟩,
  ⟨5608, .support (SupportBatch20.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok1 (by rfl) (by rfl))⟩,
  ⟨5609, .support (SupportBatch20.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok1 (by rfl) (by rfl))⟩,
  ⟨5610, .support (SupportBatch20.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok1 (by rfl) (by rfl))⟩,
  ⟨5611, .support (SupportBatch20.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok2 (by rfl) (by rfl))⟩,
  ⟨5612, .support (SupportBatch20.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok2 (by rfl) (by rfl))⟩,
  ⟨5613, .support (SupportBatch20.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok2 (by rfl) (by rfl))⟩,
  ⟨5614, .support (SupportBatch20.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok2 (by rfl) (by rfl))⟩,
  ⟨5615, .support (SupportBatch20.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok3 (by rfl) (by rfl))⟩,
  ⟨5616, .support (SupportBatch20.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok3 (by rfl) (by rfl))⟩,
  ⟨5623, .support (SupportBatch20.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok5 (by rfl) (by rfl))⟩,
  ⟨5624, .support (SupportBatch20.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok5 (by rfl) (by rfl))⟩,
  ⟨5625, .support (SupportBatch20.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok5 (by rfl) (by rfl))⟩,
  ⟨5626, .support (SupportBatch20.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok5 (by rfl) (by rfl))⟩,
  ⟨5627, .positive (stress1Chunk_sound StressBatch1.ok8 5627 (by decide))⟩,
  ⟨5628, .positive (stress1Chunk_sound StressBatch1.ok8 5628 (by decide))⟩,
  ⟨5629, .positive (stress1Chunk_sound StressBatch1.ok8 5629 (by decide))⟩,
  ⟨5630, .support (SupportBatch20.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok6 (by rfl) (by rfl))⟩,
  ⟨5631, .support (SupportBatch20.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok6 (by rfl) (by rfl))⟩,
  ⟨5632, .positive (stress1Chunk_sound StressBatch1.ok8 5632 (by decide))⟩,
  ⟨5633, .support (SupportBatch20.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok6 (by rfl) (by rfl))⟩,
  ⟨5634, .support (SupportBatch20.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok6 (by rfl) (by rfl))⟩,
  ⟨5635, .support (SupportBatch20.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok7 (by rfl) (by rfl))⟩,
  ⟨5636, .support (SupportBatch20.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok7 (by rfl) (by rfl))⟩,
  ⟨5637, .positive (stress1Chunk_sound StressBatch1.ok8 5637 (by decide))⟩,
  ⟨5638, .positive (stress1Chunk_sound StressBatch1.ok8 5638 (by decide))⟩,
  ⟨5639, .positive (stress1Chunk_sound StressBatch1.ok8 5639 (by decide))⟩,
  ⟨5640, .support (SupportBatch20.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok7 (by rfl) (by rfl))⟩,
  ⟨5641, .support (SupportBatch20.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok7 (by rfl) (by rfl))⟩,
  ⟨5642, .positive (stress1Chunk_sound StressBatch1.ok8 5642 (by decide))⟩,
  ⟨5643, .positive (stress1Chunk_sound StressBatch1.ok9 5643 (by decide))⟩,
  ⟨5644, .support (SupportBatch20.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok8 (by rfl) (by rfl))⟩,
  ⟨5645, .support (SupportBatch20.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok8 (by rfl) (by rfl))⟩,
  ⟨5646, .support (SupportBatch20.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok8 (by rfl) (by rfl))⟩,
  ⟨5647, .support (SupportBatch20.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok8 (by rfl) (by rfl))⟩,
  ⟨5648, .support (SupportBatch20.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok9 (by rfl) (by rfl))⟩,
  ⟨5649, .support (SupportBatch20.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok9 (by rfl) (by rfl))⟩,
  ⟨5650, .support (SupportBatch20.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok9 (by rfl) (by rfl))⟩,
  ⟨5651, .support (SupportBatch20.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok9 (by rfl) (by rfl))⟩,
  ⟨5652, .support (SupportBatch20.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok10 (by rfl) (by rfl))⟩,
  ⟨5653, .support (SupportBatch20.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok10 (by rfl) (by rfl))⟩,
  ⟨5654, .support (SupportBatch20.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok10 (by rfl) (by rfl))⟩,
  ⟨5655, .support (SupportBatch20.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok10 (by rfl) (by rfl))⟩,
  ⟨5656, .support (SupportBatch20.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok11 (by rfl) (by rfl))⟩,
  ⟨5657, .support (SupportBatch20.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok11 (by rfl) (by rfl))⟩,
  ⟨5658, .support (SupportBatch20.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok11 (by rfl) (by rfl))⟩,
  ⟨5659, .support (SupportBatch20.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok11 (by rfl) (by rfl))⟩,
  ⟨5660, .support (SupportBatch20.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok12 (by rfl) (by rfl))⟩,
  ⟨5661, .support (SupportBatch20.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok12 (by rfl) (by rfl))⟩,
  ⟨5662, .support (SupportBatch20.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok12 (by rfl) (by rfl))⟩,
  ⟨5663, .support (SupportBatch20.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok12 (by rfl) (by rfl))⟩,
  ⟨5665, .support (SupportBatch20.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok13 (by rfl) (by rfl))⟩,
  ⟨5666, .support (SupportBatch20.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok13 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block82.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block82.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes82
