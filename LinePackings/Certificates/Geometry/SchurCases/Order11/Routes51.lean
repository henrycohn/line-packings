module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block51
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch17

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes51
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨9555, .support (SupportBatch17.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok33 (by rfl) (by rfl))⟩,
  ⟨9556, .support (SupportBatch17.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok34 (by rfl) (by rfl))⟩,
  ⟨9557, .support (SupportBatch17.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok34 (by rfl) (by rfl))⟩,
  ⟨9558, .support (SupportBatch17.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok34 (by rfl) (by rfl))⟩,
  ⟨9559, .support (SupportBatch17.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok34 (by rfl) (by rfl))⟩,
  ⟨9560, .support (SupportBatch17.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok35 (by rfl) (by rfl))⟩,
  ⟨9561, .support (SupportBatch17.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok35 (by rfl) (by rfl))⟩,
  ⟨9562, .support (SupportBatch17.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok35 (by rfl) (by rfl))⟩,
  ⟨9563, .support (SupportBatch17.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok35 (by rfl) (by rfl))⟩,
  ⟨9564, .support (SupportBatch17.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok36 (by rfl) (by rfl))⟩,
  ⟨9565, .support (SupportBatch17.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok36 (by rfl) (by rfl))⟩,
  ⟨9567, .support (SupportBatch17.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok36 (by rfl) (by rfl))⟩,
  ⟨9568, .support (SupportBatch17.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok36 (by rfl) (by rfl))⟩,
  ⟨9569, .support (SupportBatch17.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok37 (by rfl) (by rfl))⟩,
  ⟨9575, .support (SupportBatch17.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok37 (by rfl) (by rfl))⟩,
  ⟨9576, .support (SupportBatch17.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok37 (by rfl) (by rfl))⟩,
  ⟨9577, .support (SupportBatch17.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok37 (by rfl) (by rfl))⟩,
  ⟨9578, .positive (stress1Chunk_sound StressBatch1.ok8 9578 (by decide))⟩,
  ⟨9579, .support (SupportBatch17.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok38 (by rfl) (by rfl))⟩,
  ⟨9580, .support (SupportBatch17.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok38 (by rfl) (by rfl))⟩,
  ⟨9581, .support (SupportBatch17.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok38 (by rfl) (by rfl))⟩,
  ⟨9582, .positive (stress1Chunk_sound StressBatch1.ok8 9582 (by decide))⟩,
  ⟨9583, .support (SupportBatch17.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok38 (by rfl) (by rfl))⟩,
  ⟨9584, .support (SupportBatch17.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok39 (by rfl) (by rfl))⟩,
  ⟨9585, .support (SupportBatch17.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok39 (by rfl) (by rfl))⟩,
  ⟨9586, .support (SupportBatch17.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok39 (by rfl) (by rfl))⟩,
  ⟨9587, .support (SupportBatch17.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok39 (by rfl) (by rfl))⟩,
  ⟨9588, .support (SupportBatch17.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok40 (by rfl) (by rfl))⟩,
  ⟨9589, .support (SupportBatch17.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok40 (by rfl) (by rfl))⟩,
  ⟨9590, .support (SupportBatch17.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok40 (by rfl) (by rfl))⟩,
  ⟨9591, .support (SupportBatch17.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok40 (by rfl) (by rfl))⟩,
  ⟨9592, .support (SupportBatch17.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok41 (by rfl) (by rfl))⟩,
  ⟨9593, .support (SupportBatch17.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok41 (by rfl) (by rfl))⟩,
  ⟨9594, .support (SupportBatch17.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok41 (by rfl) (by rfl))⟩,
  ⟨9596, .support (SupportBatch17.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok41 (by rfl) (by rfl))⟩,
  ⟨9597, .support (SupportBatch17.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok42 (by rfl) (by rfl))⟩,
  ⟨9598, .support (SupportBatch17.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok42 (by rfl) (by rfl))⟩,
  ⟨9599, .support (SupportBatch17.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok42 (by rfl) (by rfl))⟩,
  ⟨9600, .support (SupportBatch17.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok42 (by rfl) (by rfl))⟩,
  ⟨9601, .support (SupportBatch17.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok43 (by rfl) (by rfl))⟩,
  ⟨9603, .support (SupportBatch17.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok43 (by rfl) (by rfl))⟩,
  ⟨9605, .support (SupportBatch17.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok43 (by rfl) (by rfl))⟩,
  ⟨9606, .support (SupportBatch17.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok43 (by rfl) (by rfl))⟩,
  ⟨9607, .support (SupportBatch17.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok44 (by rfl) (by rfl))⟩,
  ⟨9608, .support (SupportBatch17.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok44 (by rfl) (by rfl))⟩,
  ⟨9609, .support (SupportBatch17.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok44 (by rfl) (by rfl))⟩,
  ⟨9610, .support (SupportBatch17.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok44 (by rfl) (by rfl))⟩,
  ⟨9619, .support (SupportBatch17.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok45 (by rfl) (by rfl))⟩,
  ⟨9620, .support (SupportBatch17.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok45 (by rfl) (by rfl))⟩,
  ⟨9621, .support (SupportBatch17.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok45 (by rfl) (by rfl))⟩,
  ⟨9622, .support (SupportBatch17.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok45 (by rfl) (by rfl))⟩,
  ⟨9623, .support (SupportBatch17.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok46 (by rfl) (by rfl))⟩,
  ⟨9624, .support (SupportBatch17.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok46 (by rfl) (by rfl))⟩,
  ⟨9625, .support (SupportBatch17.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok46 (by rfl) (by rfl))⟩,
  ⟨9626, .support (SupportBatch17.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok46 (by rfl) (by rfl))⟩,
  ⟨9627, .support (SupportBatch17.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok47 (by rfl) (by rfl))⟩,
  ⟨9628, .support (SupportBatch17.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok47 (by rfl) (by rfl))⟩,
  ⟨9630, .support (SupportBatch17.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok47 (by rfl) (by rfl))⟩,
  ⟨9631, .support (SupportBatch17.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block51.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block51.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes51
