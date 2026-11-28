module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block32
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch11
public import LinePackings.Certificates.Cases.Order11.SupportBatch12

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes32
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨5630, .support (SupportBatch11.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok36 (by rfl) (by rfl))⟩,
  ⟨5631, .positive (stress1Chunk_sound StressBatch1.ok5 5631 (by decide))⟩,
  ⟨5632, .support (SupportBatch11.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok36 (by rfl) (by rfl))⟩,
  ⟨5633, .support (SupportBatch11.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok36 (by rfl) (by rfl))⟩,
  ⟨5637, .support (SupportBatch11.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok36 (by rfl) (by rfl))⟩,
  ⟨5639, .support (SupportBatch11.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok37 (by rfl) (by rfl))⟩,
  ⟨5641, .support (SupportBatch11.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok37 (by rfl) (by rfl))⟩,
  ⟨5642, .support (SupportBatch11.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok37 (by rfl) (by rfl))⟩,
  ⟨5644, .support (SupportBatch11.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok37 (by rfl) (by rfl))⟩,
  ⟨5646, .support (SupportBatch11.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok38 (by rfl) (by rfl))⟩,
  ⟨5647, .positive (stress1Chunk_sound StressBatch1.ok5 5647 (by decide))⟩,
  ⟨5648, .positive (stress1Chunk_sound StressBatch1.ok5 5648 (by decide))⟩,
  ⟨5649, .support (SupportBatch11.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok38 (by rfl) (by rfl))⟩,
  ⟨5650, .support (SupportBatch11.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok38 (by rfl) (by rfl))⟩,
  ⟨5652, .support (SupportBatch11.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok38 (by rfl) (by rfl))⟩,
  ⟨5654, .positive (stress1Chunk_sound StressBatch1.ok5 5654 (by decide))⟩,
  ⟨5655, .support (SupportBatch11.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok39 (by rfl) (by rfl))⟩,
  ⟨5656, .support (SupportBatch11.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok39 (by rfl) (by rfl))⟩,
  ⟨5657, .support (SupportBatch11.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok39 (by rfl) (by rfl))⟩,
  ⟨5658, .support (SupportBatch11.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok39 (by rfl) (by rfl))⟩,
  ⟨5660, .support (SupportBatch11.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok40 (by rfl) (by rfl))⟩,
  ⟨5661, .support (SupportBatch11.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok40 (by rfl) (by rfl))⟩,
  ⟨5664, .support (SupportBatch11.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok40 (by rfl) (by rfl))⟩,
  ⟨5665, .support (SupportBatch11.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok40 (by rfl) (by rfl))⟩,
  ⟨5666, .support (SupportBatch11.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok41 (by rfl) (by rfl))⟩,
  ⟨5669, .support (SupportBatch11.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok41 (by rfl) (by rfl))⟩,
  ⟨5672, .support (SupportBatch11.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok41 (by rfl) (by rfl))⟩,
  ⟨5673, .support (SupportBatch11.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok41 (by rfl) (by rfl))⟩,
  ⟨5675, .positive (stress1Chunk_sound StressBatch1.ok5 5675 (by decide))⟩,
  ⟨5676, .support (SupportBatch11.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok42 (by rfl) (by rfl))⟩,
  ⟨5677, .positive (stress1Chunk_sound StressBatch1.ok5 5677 (by decide))⟩,
  ⟨5678, .support (SupportBatch11.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok42 (by rfl) (by rfl))⟩,
  ⟨5679, .support (SupportBatch11.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok42 (by rfl) (by rfl))⟩,
  ⟨5681, .positive (stress1Chunk_sound StressBatch1.ok5 5681 (by decide))⟩,
  ⟨5683, .support (SupportBatch11.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok42 (by rfl) (by rfl))⟩,
  ⟨5685, .support (SupportBatch11.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok43 (by rfl) (by rfl))⟩,
  ⟨5686, .positive (stress1Chunk_sound StressBatch1.ok5 5686 (by decide))⟩,
  ⟨5687, .support (SupportBatch11.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok43 (by rfl) (by rfl))⟩,
  ⟨5688, .support (SupportBatch11.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok43 (by rfl) (by rfl))⟩,
  ⟨5690, .positive (stress1Chunk_sound StressBatch1.ok5 5690 (by decide))⟩,
  ⟨5691, .support (SupportBatch11.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok43 (by rfl) (by rfl))⟩,
  ⟨5692, .support (SupportBatch11.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok44 (by rfl) (by rfl))⟩,
  ⟨5697, .support (SupportBatch11.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok44 (by rfl) (by rfl))⟩,
  ⟨5698, .support (SupportBatch11.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok44 (by rfl) (by rfl))⟩,
  ⟨5701, .support (SupportBatch11.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok44 (by rfl) (by rfl))⟩,
  ⟨5703, .positive (stress1Chunk_sound StressBatch1.ok5 5703 (by decide))⟩,
  ⟨5704, .support (SupportBatch11.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok45 (by rfl) (by rfl))⟩,
  ⟨5705, .support (SupportBatch11.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok45 (by rfl) (by rfl))⟩,
  ⟨5706, .support (SupportBatch11.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok45 (by rfl) (by rfl))⟩,
  ⟨5707, .support (SupportBatch11.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok45 (by rfl) (by rfl))⟩,
  ⟨5710, .support (SupportBatch11.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok46 (by rfl) (by rfl))⟩,
  ⟨5711, .support (SupportBatch11.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok46 (by rfl) (by rfl))⟩,
  ⟨5712, .support (SupportBatch11.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok46 (by rfl) (by rfl))⟩,
  ⟨5717, .support (SupportBatch11.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok46 (by rfl) (by rfl))⟩,
  ⟨5719, .support (SupportBatch11.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok47 (by rfl) (by rfl))⟩,
  ⟨5720, .positive (stress1Chunk_sound StressBatch1.ok5 5720 (by decide))⟩,
  ⟨5721, .positive (stress1Chunk_sound StressBatch1.ok5 5721 (by decide))⟩,
  ⟨5722, .support (SupportBatch11.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok47 (by rfl) (by rfl))⟩,
  ⟨5723, .support (SupportBatch11.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok47 (by rfl) (by rfl))⟩,
  ⟨5724, .support (SupportBatch11.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok47 (by rfl) (by rfl))⟩,
  ⟨5725, .positive (stress1Chunk_sound StressBatch1.ok6 5725 (by decide))⟩,
  ⟨5726, .support (SupportBatch12.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok0 (by rfl) (by rfl))⟩,
  ⟨5737, .support (SupportBatch12.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok0 (by rfl) (by rfl))⟩,
  ⟨5744, .support (SupportBatch12.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok1 (by rfl) (by rfl))⟩,
  ⟨5775, .support (SupportBatch12.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok1 (by rfl) (by rfl))⟩,
  ⟨5778, .support (SupportBatch12.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok1 (by rfl) (by rfl))⟩,
  ⟨5782, .support (SupportBatch12.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok2 (by rfl) (by rfl))⟩,
  ⟨5785, .support (SupportBatch12.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok2 (by rfl) (by rfl))⟩,
  ⟨5790, .support (SupportBatch12.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok2 (by rfl) (by rfl))⟩,
  ⟨5791, .support (SupportBatch12.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok2 (by rfl) (by rfl))⟩,
  ⟨5792, .support (SupportBatch12.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok3 (by rfl) (by rfl))⟩,
  ⟨5793, .support (SupportBatch12.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok3 (by rfl) (by rfl))⟩,
  ⟨5795, .support (SupportBatch12.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok3 (by rfl) (by rfl))⟩,
  ⟨5798, .support (SupportBatch12.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok3 (by rfl) (by rfl))⟩,
  ⟨5805, .support (SupportBatch12.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok4 (by rfl) (by rfl))⟩,
  ⟨5896, .support (SupportBatch12.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok4 (by rfl) (by rfl))⟩,
  ⟨5897, .support (SupportBatch12.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok4 (by rfl) (by rfl))⟩,
  ⟨5898, .support (SupportBatch12.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok4 (by rfl) (by rfl))⟩,
  ⟨5900, .support (SupportBatch12.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok5 (by rfl) (by rfl))⟩,
  ⟨5901, .support (SupportBatch12.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok5 (by rfl) (by rfl))⟩,
  ⟨5902, .support (SupportBatch12.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block32.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block32.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes32
