module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block85
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch27
public import LinePackings.Certificates.Cases.Order11.SupportBatch28

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes85
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨13551, .support (SupportBatch27.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok44 (by rfl) (by rfl))⟩,
  ⟨13552, .support (SupportBatch27.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok44 (by rfl) (by rfl))⟩,
  ⟨13555, .support (SupportBatch27.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok44 (by rfl) (by rfl))⟩,
  ⟨13557, .support (SupportBatch27.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok45 (by rfl) (by rfl))⟩,
  ⟨13558, .positive (stress1Chunk_sound StressBatch2.ok1 13558 (by decide))⟩,
  ⟨13559, .support (SupportBatch27.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok45 (by rfl) (by rfl))⟩,
  ⟨13560, .support (SupportBatch27.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok45 (by rfl) (by rfl))⟩,
  ⟨13561, .positive (stress1Chunk_sound StressBatch2.ok1 13561 (by decide))⟩,
  ⟨13562, .support (SupportBatch27.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok45 (by rfl) (by rfl))⟩,
  ⟨13563, .support (SupportBatch27.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok46 (by rfl) (by rfl))⟩,
  ⟨13564, .support (SupportBatch27.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok46 (by rfl) (by rfl))⟩,
  ⟨13565, .support (SupportBatch27.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok46 (by rfl) (by rfl))⟩,
  ⟨13566, .support (SupportBatch27.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok46 (by rfl) (by rfl))⟩,
  ⟨13568, .support (SupportBatch27.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok47 (by rfl) (by rfl))⟩,
  ⟨13569, .support (SupportBatch27.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok47 (by rfl) (by rfl))⟩,
  ⟨13570, .support (SupportBatch27.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok47 (by rfl) (by rfl))⟩,
  ⟨13571, .support (SupportBatch27.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok47 (by rfl) (by rfl))⟩,
  ⟨13572, .support (SupportBatch27.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok48 (by rfl) (by rfl))⟩,
  ⟨13573, .support (SupportBatch27.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok48 (by rfl) (by rfl))⟩,
  ⟨13574, .support (SupportBatch27.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok48 (by rfl) (by rfl))⟩,
  ⟨13575, .support (SupportBatch27.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok48 (by rfl) (by rfl))⟩,
  ⟨13576, .support (SupportBatch27.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok49 (by rfl) (by rfl))⟩,
  ⟨13577, .support (SupportBatch27.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok49 (by rfl) (by rfl))⟩,
  ⟨13578, .support (SupportBatch27.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok49 (by rfl) (by rfl))⟩,
  ⟨13580, .support (SupportBatch27.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok49 (by rfl) (by rfl))⟩,
  ⟨13582, .support (SupportBatch28.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok0 (by rfl) (by rfl))⟩,
  ⟨13583, .positive (stress1Chunk_sound StressBatch2.ok1 13583 (by decide))⟩,
  ⟨13584, .support (SupportBatch28.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok0 (by rfl) (by rfl))⟩,
  ⟨13585, .support (SupportBatch28.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok0 (by rfl) (by rfl))⟩,
  ⟨13586, .support (SupportBatch28.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok0 (by rfl) (by rfl))⟩,
  ⟨13587, .support (SupportBatch28.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok1 (by rfl) (by rfl))⟩,
  ⟨13588, .support (SupportBatch28.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok1 (by rfl) (by rfl))⟩,
  ⟨13589, .support (SupportBatch28.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok1 (by rfl) (by rfl))⟩,
  ⟨13590, .support (SupportBatch28.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok1 (by rfl) (by rfl))⟩,
  ⟨13591, .support (SupportBatch28.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok2 (by rfl) (by rfl))⟩,
  ⟨13592, .support (SupportBatch28.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok2 (by rfl) (by rfl))⟩,
  ⟨13593, .support (SupportBatch28.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok2 (by rfl) (by rfl))⟩,
  ⟨13594, .support (SupportBatch28.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok2 (by rfl) (by rfl))⟩,
  ⟨13595, .support (SupportBatch28.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok3 (by rfl) (by rfl))⟩,
  ⟨13596, .support (SupportBatch28.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok3 (by rfl) (by rfl))⟩,
  ⟨13598, .support (SupportBatch28.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok3 (by rfl) (by rfl))⟩,
  ⟨13599, .support (SupportBatch28.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok3 (by rfl) (by rfl))⟩,
  ⟨13601, .support (SupportBatch28.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok4 (by rfl) (by rfl))⟩,
  ⟨13602, .support (SupportBatch28.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok4 (by rfl) (by rfl))⟩,
  ⟨13603, .support (SupportBatch28.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok4 (by rfl) (by rfl))⟩,
  ⟨13604, .support (SupportBatch28.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok4 (by rfl) (by rfl))⟩,
  ⟨13605, .support (SupportBatch28.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok5 (by rfl) (by rfl))⟩,
  ⟨13606, .support (SupportBatch28.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok5 (by rfl) (by rfl))⟩,
  ⟨13608, .support (SupportBatch28.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok5 (by rfl) (by rfl))⟩,
  ⟨13609, .support (SupportBatch28.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok5 (by rfl) (by rfl))⟩,
  ⟨13610, .support (SupportBatch28.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok6 (by rfl) (by rfl))⟩,
  ⟨13611, .positive (stress1Chunk_sound StressBatch2.ok1 13611 (by decide))⟩,
  ⟨13612, .support (SupportBatch28.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok6 (by rfl) (by rfl))⟩,
  ⟨13613, .positive (stress1Chunk_sound StressBatch2.ok1 13613 (by decide))⟩,
  ⟨13614, .support (SupportBatch28.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok6 (by rfl) (by rfl))⟩,
  ⟨13615, .support (SupportBatch28.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok6 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block85.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block85.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes85
