module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block101
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch32
public import LinePackings.Certificates.Cases.Order11.SupportBatch33

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes101
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨15565, .support (SupportBatch32.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok38 (by rfl) (by rfl))⟩,
  ⟨15566, .support (SupportBatch32.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok38 (by rfl) (by rfl))⟩,
  ⟨15567, .support (SupportBatch32.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok39 (by rfl) (by rfl))⟩,
  ⟨15568, .support (SupportBatch32.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok39 (by rfl) (by rfl))⟩,
  ⟨15570, .positive (stress1Chunk_sound StressBatch2.ok4 15570 (by decide))⟩,
  ⟨15571, .support (SupportBatch32.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok39 (by rfl) (by rfl))⟩,
  ⟨15572, .support (SupportBatch32.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok39 (by rfl) (by rfl))⟩,
  ⟨15573, .positive (stress1Chunk_sound StressBatch2.ok4 15573 (by decide))⟩,
  ⟨15574, .support (SupportBatch32.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok40 (by rfl) (by rfl))⟩,
  ⟨15575, .support (SupportBatch32.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok40 (by rfl) (by rfl))⟩,
  ⟨15576, .support (SupportBatch32.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok40 (by rfl) (by rfl))⟩,
  ⟨15577, .support (SupportBatch32.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok40 (by rfl) (by rfl))⟩,
  ⟨15578, .support (SupportBatch32.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok41 (by rfl) (by rfl))⟩,
  ⟨15579, .support (SupportBatch32.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok41 (by rfl) (by rfl))⟩,
  ⟨15580, .support (SupportBatch32.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok41 (by rfl) (by rfl))⟩,
  ⟨15581, .support (SupportBatch32.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok41 (by rfl) (by rfl))⟩,
  ⟨15582, .support (SupportBatch32.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok42 (by rfl) (by rfl))⟩,
  ⟨15583, .support (SupportBatch32.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok42 (by rfl) (by rfl))⟩,
  ⟨15584, .support (SupportBatch32.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok42 (by rfl) (by rfl))⟩,
  ⟨15585, .support (SupportBatch32.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok42 (by rfl) (by rfl))⟩,
  ⟨15586, .support (SupportBatch32.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok43 (by rfl) (by rfl))⟩,
  ⟨15587, .support (SupportBatch32.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok43 (by rfl) (by rfl))⟩,
  ⟨15588, .support (SupportBatch32.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok43 (by rfl) (by rfl))⟩,
  ⟨15589, .support (SupportBatch32.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok43 (by rfl) (by rfl))⟩,
  ⟨15590, .support (SupportBatch32.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok44 (by rfl) (by rfl))⟩,
  ⟨15592, .support (SupportBatch32.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok44 (by rfl) (by rfl))⟩,
  ⟨15593, .support (SupportBatch32.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok44 (by rfl) (by rfl))⟩,
  ⟨15594, .support (SupportBatch32.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok44 (by rfl) (by rfl))⟩,
  ⟨15595, .support (SupportBatch32.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok45 (by rfl) (by rfl))⟩,
  ⟨15596, .support (SupportBatch32.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok45 (by rfl) (by rfl))⟩,
  ⟨15597, .support (SupportBatch32.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok45 (by rfl) (by rfl))⟩,
  ⟨15598, .support (SupportBatch32.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok45 (by rfl) (by rfl))⟩,
  ⟨15599, .support (SupportBatch32.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok46 (by rfl) (by rfl))⟩,
  ⟨15600, .support (SupportBatch32.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok46 (by rfl) (by rfl))⟩,
  ⟨15601, .support (SupportBatch32.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok46 (by rfl) (by rfl))⟩,
  ⟨15603, .support (SupportBatch32.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok46 (by rfl) (by rfl))⟩,
  ⟨15604, .support (SupportBatch32.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok47 (by rfl) (by rfl))⟩,
  ⟨15605, .support (SupportBatch32.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok47 (by rfl) (by rfl))⟩,
  ⟨15606, .support (SupportBatch32.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok47 (by rfl) (by rfl))⟩,
  ⟨15607, .support (SupportBatch32.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok47 (by rfl) (by rfl))⟩,
  ⟨15608, .support (SupportBatch32.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok48 (by rfl) (by rfl))⟩,
  ⟨15609, .support (SupportBatch32.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok48 (by rfl) (by rfl))⟩,
  ⟨15610, .support (SupportBatch32.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok48 (by rfl) (by rfl))⟩,
  ⟨15611, .support (SupportBatch32.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok48 (by rfl) (by rfl))⟩,
  ⟨15612, .support (SupportBatch32.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok49 (by rfl) (by rfl))⟩,
  ⟨15613, .support (SupportBatch32.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok49 (by rfl) (by rfl))⟩,
  ⟨15614, .support (SupportBatch32.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok49 (by rfl) (by rfl))⟩,
  ⟨15616, .support (SupportBatch32.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok49 (by rfl) (by rfl))⟩,
  ⟨15618, .support (SupportBatch33.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok0 (by rfl) (by rfl))⟩,
  ⟨15619, .support (SupportBatch33.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok0 (by rfl) (by rfl))⟩,
  ⟨15620, .support (SupportBatch33.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok0 (by rfl) (by rfl))⟩,
  ⟨15621, .support (SupportBatch33.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok0 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block101.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block101.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes101
