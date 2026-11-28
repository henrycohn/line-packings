module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block97
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch31
public import LinePackings.Certificates.Cases.Order11.SupportBatch32

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes97
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨15247, .support (SupportBatch31.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok36 (by rfl) (by rfl))⟩,
  ⟨15249, .positive (stress1Chunk_sound StressBatch2.ok4 15249 (by decide))⟩,
  ⟨15250, .support (SupportBatch31.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok36 (by rfl) (by rfl))⟩,
  ⟨15251, .support (SupportBatch31.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok37 (by rfl) (by rfl))⟩,
  ⟨15252, .support (SupportBatch31.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok37 (by rfl) (by rfl))⟩,
  ⟨15253, .support (SupportBatch31.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok37 (by rfl) (by rfl))⟩,
  ⟨15254, .support (SupportBatch31.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok37 (by rfl) (by rfl))⟩,
  ⟨15256, .support (SupportBatch31.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok38 (by rfl) (by rfl))⟩,
  ⟨15257, .support (SupportBatch31.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok38 (by rfl) (by rfl))⟩,
  ⟨15258, .support (SupportBatch31.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok38 (by rfl) (by rfl))⟩,
  ⟨15260, .positive (stress1Chunk_sound StressBatch2.ok4 15260 (by decide))⟩,
  ⟨15261, .support (SupportBatch31.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok38 (by rfl) (by rfl))⟩,
  ⟨15262, .positive (stress1Chunk_sound StressBatch2.ok4 15262 (by decide))⟩,
  ⟨15263, .support (SupportBatch31.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok39 (by rfl) (by rfl))⟩,
  ⟨15265, .support (SupportBatch31.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok39 (by rfl) (by rfl))⟩,
  ⟨15268, .support (SupportBatch31.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok39 (by rfl) (by rfl))⟩,
  ⟨15272, .support (SupportBatch31.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok40 (by rfl) (by rfl))⟩,
  ⟨15274, .support (SupportBatch31.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok40 (by rfl) (by rfl))⟩,
  ⟨15276, .support (SupportBatch31.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok40 (by rfl) (by rfl))⟩,
  ⟨15281, .support (SupportBatch31.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok40 (by rfl) (by rfl))⟩,
  ⟨15282, .support (SupportBatch31.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok41 (by rfl) (by rfl))⟩,
  ⟨15283, .support (SupportBatch31.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok41 (by rfl) (by rfl))⟩,
  ⟨15284, .support (SupportBatch31.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok41 (by rfl) (by rfl))⟩,
  ⟨15288, .support (SupportBatch31.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok41 (by rfl) (by rfl))⟩,
  ⟨15289, .support (SupportBatch31.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok42 (by rfl) (by rfl))⟩,
  ⟨15297, .support (SupportBatch31.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok42 (by rfl) (by rfl))⟩,
  ⟨15298, .support (SupportBatch31.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok42 (by rfl) (by rfl))⟩,
  ⟨15299, .support (SupportBatch31.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok42 (by rfl) (by rfl))⟩,
  ⟨15300, .support (SupportBatch31.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok43 (by rfl) (by rfl))⟩,
  ⟨15302, .support (SupportBatch31.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok43 (by rfl) (by rfl))⟩,
  ⟨15303, .support (SupportBatch31.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok43 (by rfl) (by rfl))⟩,
  ⟨15305, .support (SupportBatch31.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok44 (by rfl) (by rfl))⟩,
  ⟨15307, .support (SupportBatch31.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok44 (by rfl) (by rfl))⟩,
  ⟨15309, .support (SupportBatch31.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok44 (by rfl) (by rfl))⟩,
  ⟨15312, .support (SupportBatch31.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok44 (by rfl) (by rfl))⟩,
  ⟨15313, .support (SupportBatch31.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok45 (by rfl) (by rfl))⟩,
  ⟨15314, .support (SupportBatch31.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok45 (by rfl) (by rfl))⟩,
  ⟨15316, .support (SupportBatch31.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok45 (by rfl) (by rfl))⟩,
  ⟨15317, .support (SupportBatch31.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok46 (by rfl) (by rfl))⟩,
  ⟨15319, .support (SupportBatch31.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok46 (by rfl) (by rfl))⟩,
  ⟨15320, .support (SupportBatch31.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok46 (by rfl) (by rfl))⟩,
  ⟨15321, .support (SupportBatch31.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok46 (by rfl) (by rfl))⟩,
  ⟨15323, .support (SupportBatch31.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok47 (by rfl) (by rfl))⟩,
  ⟨15324, .support (SupportBatch31.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok47 (by rfl) (by rfl))⟩,
  ⟨15329, .support (SupportBatch31.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok47 (by rfl) (by rfl))⟩,
  ⟨15330, .support (SupportBatch31.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok47 (by rfl) (by rfl))⟩,
  ⟨15332, .support (SupportBatch31.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok48 (by rfl) (by rfl))⟩,
  ⟨15333, .support (SupportBatch31.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok48 (by rfl) (by rfl))⟩,
  ⟨15335, .support (SupportBatch31.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok48 (by rfl) (by rfl))⟩,
  ⟨15348, .support (SupportBatch31.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok48 (by rfl) (by rfl))⟩,
  ⟨15350, .support (SupportBatch31.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok49 (by rfl) (by rfl))⟩,
  ⟨15351, .support (SupportBatch31.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok49 (by rfl) (by rfl))⟩,
  ⟨15352, .positive (stress1Chunk_sound StressBatch2.ok4 15352 (by decide))⟩,
  ⟨15353, .support (SupportBatch31.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok49 (by rfl) (by rfl))⟩,
  ⟨15354, .support (SupportBatch31.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok49 (by rfl) (by rfl))⟩,
  ⟨15355, .support (SupportBatch32.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok0 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block97.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block97.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes97
